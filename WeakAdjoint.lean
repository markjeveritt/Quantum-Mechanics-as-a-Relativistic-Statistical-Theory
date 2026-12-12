module
public import MassShell
import all MassShell

public section

/-!
# Preservation in the Dirac self-adjoint sector

The paper requires the generator and the formal state to be Dirac self-adjoint
after Eq. (41). The combined theorem in MassShell also applies to states without
this property. Here we derive A20 from the left zero-sector equation (A21)
for self-adjoint distributions, with a real formal parameter.

Conjugate a distribution by conjugating its test function and then its value.
This preserves complex linearity. The weak-action lemmas in MassShell let us
prove the adjoint identity on every distribution by checking it on smooth data.
-/

noncomputable section
namespace MassShell.CompositionAndTransport
open scoped ComplexConjugate
open MeasureTheory

def conjugate_test : PhaseTests →L[ℝ] PhaseTests :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem lemma_conjugate_test_smul (c : ℂ) (φ : PhaseTests) :
    conjugate_test (c • φ) = conj c • conjugate_test φ := by
  ext x
  change conj (c * φ x) = conj c * conj (φ x)
  exact map_mul _ _ _

def conjugate_distribution (T : ScalarDistribution) : ScalarDistribution where
  toFun φ := conj (T (conjugate_test φ))
  map_add' φ ψ := by simp
  map_smul' c φ := by simp [lemma_conjugate_test_smul]
  cont := Complex.continuous_conj.comp (T.continuous.comp conjugate_test.continuous)

def weak_hermitian_transpose (W : EnsembleDistribution) : EnsembleDistribution :=
  Matrix.of fun i j => conjugate_distribution (W j i)

/-- Dirac adjunction with a constant metric, on the continuous dual of test functions. -/
def weak_dirac_adjoint (metric : SpinMatrix) (W : EnsembleDistribution) :=
  weak_block (constant_matrix metric) (constant_matrix metric) (weak_hermitian_transpose W)

theorem lemma_hermitian_transpose_regular (F : SmoothMatrixSymbol) :
    weak_hermitian_transpose (regular_ensemble F) = regular_ensemble (hermitian_field F) := by
  ext i j φ
  change conj (regular_distribution (fun z => F.val z j i) (conjugate_test φ)) =
    regular_distribution (fun z => (hermitian_field F).val z i j) φ
  rw [lemma_regular_evaluation (F.property j i).continuous,
    lemma_regular_evaluation ((hermitian_field F).property i j).continuous, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  change conj (conj (φ z) * F.val z j i) = φ z * conj (F.val z j i)
  simp

theorem lemma_weak_adjoint_regular (metric : SpinMatrix) (F : SmoothMatrixSymbol) :
    weak_dirac_adjoint metric (regular_ensemble F) =
      regular_ensemble (dirac_adjoint metric F) := by
  unfold weak_dirac_adjoint weak_block left_multiply right_multiply
  rw [lemma_hermitian_transpose_regular, lemma_mixed_multiplication_extends,
    lemma_mixed_multiplication_extends]
  rfl

/-- Transposition and conjugation on both sides of a weak action leave another
weak action. The two conjugations restore complex linearity. -/
theorem lemma_conjugated_action_is_weak
    {action : EnsembleDistribution → EnsembleDistribution} (is_weak : weak_action action) :
    weak_action (fun W => weak_hermitian_transpose (action (weak_hermitian_transpose W))) := by
  intro i j φ
  obtain ⟨tests, represents_action⟩ := is_weak j i (conjugate_test φ)
  have evaluate (W : EnsembleDistribution) :
      action W j i (conjugate_test φ) = ∑ r, ∑ s, W r s (tests r s) :=
    (congrFun represents_action W).symm
  have formula : (fun W => weak_hermitian_transpose (action (weak_hermitian_transpose W)) i j φ) =
      ∑ r, ∑ s, (fun W : EnsembleDistribution => W s r (conjugate_test (tests r s))) := by
    funext W
    change conj (action (weak_hermitian_transpose W) j i (conjugate_test φ)) = _
    rw [evaluate]
    simp [Finset.sum_apply, weak_hermitian_transpose, conjugate_distribution]
  rw [formula]
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => lemma_single_test s r _

theorem lemma_weak_adjoint_sandwich (metric : SpinMatrix)
    {action : EnsembleDistribution → EnsembleDistribution} (is_weak : weak_action action) :
    weak_action (fun W => weak_dirac_adjoint metric (action (weak_dirac_adjoint metric W))) := by
  let block := weak_block (constant_matrix metric) (constant_matrix metric)
  have block_is_weak : weak_action block := lemma_block_is_weak _ _
  have inner_weak := lemma_weak_action_comp (A := action) (B := block) is_weak block_is_weak
  exact lemma_weak_action_comp (A := block)
    (B := fun W => weak_hermitian_transpose (action (block (weak_hermitian_transpose W))))
    block_is_weak (lemma_conjugated_action_is_weak inner_weak)

theorem lemma_dirac_adjoint_twice (metric : SpinMatrix)
    (hermitian : metric.conjTranspose = metric) (square : metric * metric = 1)
    (F : SmoothMatrixSymbol) :
    dirac_adjoint metric (dirac_adjoint metric F) = F := by
  apply Subtype.ext
  funext z
  change metric * (metric * (F.val z).conjTranspose * metric).conjTranspose * metric = F.val z
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hermitian,
    Matrix.conjTranspose_conjTranspose, ← mul_assoc, square, one_mul,
    mul_assoc, square, mul_one]

/-- The right action is the adjoint of the left action with the arguments
reversed. This holds on all distribution-valued inputs, including singular ones. -/
theorem lemma_weak_moyal_adjoint_sandwich (metric : SpinMatrix)
    (hermitian : metric.conjTranspose = metric) (square : metric * metric = 1)
    (H : SmoothMatrixSymbol) (order : ℕ) (W : EnsembleDistribution) :
    weak_dirac_adjoint metric
      (distribution_moyal_coefficient .generator_left order H (weak_dirac_adjoint metric W)) =
    distribution_moyal_coefficient .generator_right order (dirac_adjoint metric H) W := by
  have equality := lemma_weak_action_ext
    (lemma_weak_adjoint_sandwich metric (lemma_moyal_action_is_weak .generator_left order H))
    (lemma_moyal_action_is_weak .generator_right order (dirac_adjoint metric H))
  apply congrFun (equality _) W
  intro F
  rw [lemma_weak_adjoint_regular, corollary_distribution_action_of_selected_product,
    lemma_weak_adjoint_regular, corollary_distribution_action_of_selected_product]
  change regular_ensemble (dirac_adjoint metric (moyal_family order H (dirac_adjoint metric F))) =
    regular_ensemble (moyal_family order F (dirac_adjoint metric H))
  rw [theorem_constructed_dirac_adjoint metric square,
    lemma_dirac_adjoint_twice metric hermitian square]

/-- Double adjunction is the identity on the whole distribution space. -/
theorem lemma_weak_dirac_adjoint_twice (metric : SpinMatrix)
    (hermitian : metric.conjTranspose = metric) (square : metric * metric = 1)
    (W : EnsembleDistribution) :
    weak_dirac_adjoint metric (weak_dirac_adjoint metric W) = W := by
  have identity_is_weak : weak_action id := fun i j φ => lemma_single_test i j φ
  have equality := lemma_weak_action_ext
    (lemma_weak_adjoint_sandwich metric identity_is_weak) identity_is_weak
  apply congrFun (equality _) W
  intro F
  simp only [id_eq, lemma_weak_adjoint_regular, lemma_dirac_adjoint_twice metric hermitian square]

/-- The adjoint law of A12 extends to a smooth left factor and a distributional
right factor. Each coefficient can be treated separately because λ is real. -/
theorem theorem_weak_moyal_adjoint (metric : SpinMatrix)
    (hermitian : metric.conjTranspose = metric) (square : metric * metric = 1)
    (H : SmoothMatrixSymbol) (order : ℕ) (W : EnsembleDistribution) :
    weak_dirac_adjoint metric (distribution_moyal_coefficient .generator_left order H W) =
      distribution_moyal_coefficient .generator_right order (dirac_adjoint metric H)
        (weak_dirac_adjoint metric W) := by
  have reversed := lemma_weak_moyal_adjoint_sandwich metric hermitian square H order
    (weak_dirac_adjoint metric W)
  rwa [lemma_weak_dirac_adjoint_twice metric hermitian square] at reversed

/-- The adjoint preserves sums, which is all we need for a real formal parameter. -/
def weak_adjoint_additive (metric : SpinMatrix) : EnsembleDistribution →+ EnsembleDistribution where
  toFun := weak_dirac_adjoint metric
  map_zero' := by
    have zero : weak_dirac_adjoint metric (regular_ensemble 0) =
        regular_ensemble (dirac_adjoint metric 0) := lemma_weak_adjoint_regular _ _
    have adj_zero : dirac_adjoint metric 0 = 0 := by
      apply Subtype.ext
      funext z
      change metric * (0 : SpinMatrix).conjTranspose * metric = 0
      rw [Matrix.conjTranspose_zero, mul_zero, zero_mul]
    rwa [adj_zero, map_zero] at zero
  map_add' U V := by
    let P := constant_matrix metric
    have add : weak_hermitian_transpose (U + V) =
        weak_hermitian_transpose U + weak_hermitian_transpose V := by
      ext i j φ
      change conj (U j i (conjugate_test φ) + V j i (conjugate_test φ)) =
        conj (U j i (conjugate_test φ)) + conj (V j i (conjugate_test φ))
      exact map_add _ _ _
    have block_add (X Y : EnsembleDistribution) :
        weak_block P P (X + Y) = weak_block P P X + weak_block P P Y := by
      have sub := lemma_weak_map_sub (lemma_block_is_weak P P) (X + Y) Y
      rw [add_sub_cancel_right] at sub
      exact (eq_sub_iff_add_eq.mp sub).symm
    unfold weak_dirac_adjoint
    rw [add, block_add]

/-- With the paper's reality conditions, the left equation implies both the
right equation and all-order preservation. The statement is coefficientwise.
It assumes no existence result for the proposed state. -/
theorem theorem_left_sector_implies_right_and_preservation
    (metric : SpinMatrix) (hermitian : metric.conjTranspose = metric)
    (square : metric * metric = 1)
    (H : SmoothMatrixSymbol) (W : ℕ → EnsembleDistribution)
    (generator_real : dirac_adjoint metric H = H)
    (state_real : ∀ n, weak_dirac_adjoint metric (W n) = W n)
    (left_sector : ∀ n, distribution_product_order .generator_left n H W = 0) :
    (∀ n, distribution_product_order .generator_right n H W = 0) ∧
    (∀ n, distribution_product_order .generator_left n H W -
      distribution_product_order .generator_right n H W = 0) := by
  have right_sector (n : ℕ) : distribution_product_order .generator_right n H W = 0 := by
    have adjoint_of_left := congrArg (weak_adjoint_additive metric) (left_sector n)
    unfold distribution_product_order at adjoint_of_left ⊢
    rw [map_sum, map_zero] at adjoint_of_left
    refine Eq.trans (Finset.sum_congr rfl ?_) adjoint_of_left
    intro k _
    have reversed := theorem_weak_moyal_adjoint metric hermitian square H k (W (n-k))
    rw [state_real, generator_real] at reversed
    exact reversed.symm
  exact ⟨right_sector, fun n => by rw [left_sector n, right_sector n, sub_zero]⟩

/-- For the explicit Clifford pencil and real κ, the generator is Dirac self-adjoint.
Here γ⁰ is the metric in the same representation as the pencil. -/
theorem lemma_real_generator_is_dirac_self_adjoint
    (κ : PhasePoint → FourMomentum) (b : ℝ) (H : SmoothMatrixSymbol)
    (generator : ∀ z, H.val z = four_component_factor (κ z) - b • 1) :
    dirac_adjoint (gamma_axis 0) H = H := by
  have pencil (p : FourMomentum) :
      (four_component_factor p).conjTranspose * gamma_axis 0 =
        gamma_axis 0 * four_component_factor p := by
    have expand : four_component_factor p = ∑ i, p i • gamma_axis i := by
      have decompose : (∑ i : Fin 4, p i • Pi.single i (1 : ℝ)) = p := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      simpa only [map_sum, map_smul, gamma_axis] using
        (congrArg four_component_factor decompose).symm
    rw [expand, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
      lemma_gamma_dirac_hermiticity]
  apply Subtype.ext
  funext z
  change gamma_axis 0 * (H.val z).conjTranspose * gamma_axis 0 = H.val z
  have square := lemma_time_gamma_is_dirac_metric.2
  rw [generator, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one, mul_assoc, sub_mul, pencil, smul_mul_assoc, one_mul,
    mul_sub, ← mul_assoc, square, one_mul, mul_smul_comm, square]

/-- A proposed action has one smooth argument and one distributional argument. -/
abbrev DistributionAction :=
  ProductSide → ℕ → SmoothMatrixSymbol → EnsembleDistribution → EnsembleDistribution

/-- Weak continuity is expressed by representability against compactly supported
smooth tests. The action must agree with the given product on regular ensembles. -/
def ansatz_weak_extension (C : CoefficientFamily) (action : DistributionAction) : Prop :=
  ∀ side n H, weak_action (action side n H) ∧
    ∀ F, action side n H (regular_ensemble F) = regular_ensemble
      (match side with
       | .generator_left => C n H F
       | .generator_right => C n F H)

/-- Agreement on regular fields determines the action on singular data as well. -/
theorem lemma_graded_extension_equals_moyal
    (metric : SpinMatrix) (square : metric * metric = 1)
    (C : CoefficientFamily) (admissible : ansatz_graded_field_product metric C)
    (action : DistributionAction) (extends_product : ansatz_weak_extension C action) :
    action = distribution_moyal_coefficient := by
  have selected := lemma_graded_field_product_equals_moyal metric square C admissible
  subst C
  funext side n H
  obtain ⟨is_weak, agrees⟩ := extends_product side n H
  apply lemma_weak_action_ext is_weak (lemma_moyal_action_is_weak side n H)
  intro F
  rw [agrees, corollary_distribution_action_of_selected_product]
  cases side <;> rfl

theorem theorem_exists_unique_weak_extension
    (metric : SpinMatrix) (square : metric * metric = 1)
    (C : CoefficientFamily) (admissible : ansatz_graded_field_product metric C) :
    ∃! action, ansatz_weak_extension C action := by
  refine ⟨distribution_moyal_coefficient, ?_,
    lemma_graded_extension_equals_moyal metric square C admissible⟩
  rw [lemma_graded_field_product_equals_moyal metric square C admissible]
  intro side n H
  exact ⟨lemma_moyal_action_is_weak side n H,
    corollary_distribution_action_of_selected_product side n H⟩

/-- A21 in the zero sector, stated using the proposed action before its selection. -/
def ansatz_weak_left_zero_sector (action : DistributionAction)
    (H : SmoothMatrixSymbol) (W : ℕ → EnsembleDistribution) : Prop :=
  ∀ n, (∑ k ∈ Finset.range (n+1), action .generator_left k H (W (n-k))) = 0

/-- Section 5 with a distribution-valued ensemble and the reality conditions after
Eq. (41). A18 enters as homogeneity. First select the product and its weak extension.
For a real Clifford generator and coefficientwise self-adjoint W, A21 now implies
both equations of (89) and the whole A20 hierarchy. This is a conditional result
for a proposed series. Existence for massive free data is in FreeShellExistence. -/
theorem theorem_distributional_argument_from_graded_fields
    (C : CoefficientFamily) (admissible : ansatz_graded_field_product (gamma_axis 0) C)
    (action : DistributionAction) (extends_product : ansatz_weak_extension C action)
    (κ : PhasePoint → FourMomentum) (b : ℝ) (H : SmoothMatrixSymbol)
    (generator : ∀ z, H.val z = four_component_factor (κ z) - b • 1)
    (W : ℕ → EnsembleDistribution)
    (state_real : ∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n)
    (left_sector : ansatz_weak_left_zero_sector action H W) :
    C = moyal_family ∧ action = distribution_moyal_coefficient ∧
    (∀ n side, distribution_product_order side n H W = 0) ∧
    (∀ n, distribution_product_order .generator_left n H W -
      distribution_product_order .generator_right n H W = 0) := by
  obtain ⟨hermitian, square⟩ := lemma_time_gamma_is_dirac_metric
  have selected := lemma_graded_field_product_equals_moyal _ square C admissible
  have extended := lemma_graded_extension_equals_moyal _ square C admissible action extends_product
  rw [extended] at left_sector
  have generator_real := lemma_real_generator_is_dirac_self_adjoint κ b H generator
  obtain ⟨right_sector, preservation⟩ := theorem_left_sector_implies_right_and_preservation
    _ hermitian square H W generator_real state_real left_sector
  refine ⟨selected, extended, ?_, preservation⟩
  intro n side
  cases side with
  | generator_left => exact left_sector n
  | generator_right => exact right_sector n

/-!
## Why the spectral value in Eq. (83) vanishes

Ansatz 21 continues the selected sector by Eq. (82). The shift ε is a single real
constant, independent of the formal parameter. The classical constraint (29) and
a nonzero leading distribution then fix its value. No equation for transport is used.
-/

/-- Extend A15 to the singular ensemble. For the shift by ε times the identity,
only the zeroth coefficient changes. Test functions determine the weak action,
so it suffices to check the identity on regular ensembles. -/
theorem lemma_constant_shift_of_weak_left_action
    (C : CoefficientFamily) (neutral : ansatz_constant_matrix_neutrality C)
    (action : DistributionAction) (extends_product : ansatz_weak_extension C action)
    (H : SmoothMatrixSymbol) (ε : ℝ) (k : ℕ) (W : EnsembleDistribution) :
    action .generator_left k (H - constant_matrix ((ε : ℂ) • 1)) W =
      action .generator_left k H W - (if k = 0 then (ε : ℂ) else 0) • W := by
  let shift := constant_matrix ((ε : ℂ) • 1)
  let scalar : ℂ := if k = 0 then (ε : ℂ) else 0
  have subtraction_is_weak :
      weak_action (fun V => action .generator_left k H V - scalar • V) := by
    intro i j φ
    exact test_pairing.range.sub_mem ((extends_product .generator_left k H).1 i j φ)
      (test_pairing.range.smul_mem scalar (lemma_single_test i j φ))
  have agreement (F : SmoothMatrixSymbol) :
      action .generator_left k (H - shift) (regular_ensemble F) =
        action .generator_left k H (regular_ensemble F) - scalar • regular_ensemble F := by
    have scalar_product : shift * F = (ε : ℂ) • F := by
      apply Subtype.ext
      funext z
      change ((ε : ℂ) • (1 : SpinMatrix)) * F.val z = (ε : ℂ) • F.val z
      rw [smul_mul_assoc, one_mul]
    have shift_term : C k shift F = scalar • F := by
      rw [(neutral k ((ε : ℂ) • 1) F).1]
      by_cases order_zero : k = 0 <;> simp [scalar, order_zero, ← scalar_product, shift]
    rw [(extends_product .generator_left k (H - shift)).2 F,
      (extends_product .generator_left k H).2 F]
    change regular_ensemble (C k (H - shift) F) = regular_ensemble (C k H F) - _
    rw [map_sub, LinearMap.sub_apply, shift_term, map_sub, map_smul]
  exact congrFun (lemma_weak_action_ext (extends_product .generator_left k (H - shift)).1
    subtraction_is_weak agreement) W

/-- Eq. (82) implies the left equality in Eq. (83). Only k = 0 contributes
to the shift in the coefficient of order n, where it multiplies W n. -/
theorem theorem_shifted_constraint_gives_left_spectral_equation
    (C : CoefficientFamily) (neutral : ansatz_constant_matrix_neutrality C)
    (action : DistributionAction) (extends_product : ansatz_weak_extension C action)
    (H : SmoothMatrixSymbol) (W : ℕ → EnsembleDistribution) (ε : ℝ)
    (shifted_constraint :
      ansatz_weak_left_zero_sector action (H - constant_matrix ((ε : ℂ) • 1)) W) :
    ∀ n, (∑ k ∈ Finset.range (n+1), action .generator_left k H (W (n-k))) =
      (ε : ℂ) • W n := by
  intro n
  have at_order := shifted_constraint n
  simp only [lemma_constant_shift_of_weak_left_action C neutral action extends_product,
    Finset.sum_sub_distrib] at at_order
  apply (sub_eq_zero.mp at_order).trans
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [ite_eq_left rfl, Nat.sub_zero]
  · intro k _ positive_order
    rw [ite_eq_right positive_order]
    exact zero_smul ℂ (W (n-k))

/-- At order zero, Eq. (83) reads H W₀ = ε W₀. Eq. (29) makes the left side
zero, and W₀ ≠ 0 permits cancellation. A formal series of spectral values would
only have its constant term fixed by this argument. -/
theorem lemma_nonzero_classical_ensemble_forces_zero_spectral_value
    (H : SmoothMatrixSymbol) (W : ℕ → EnsembleDistribution) (ε : ℝ)
    (nonzero_leading_term : W 0 ≠ 0)
    (classical_constraint : mixed_multiplication .generator_left H (W 0) = 0)
    (left_equation : ∀ n, distribution_product_order .generator_left n H W = (ε : ℂ) • W n) :
    ε = 0 := by
  have scalar_annihilates_ensemble : (ε : ℂ) • W 0 = 0 := by
    simpa [distribution_product_order, lemma_distribution_order_zero, classical_constraint]
      using (left_equation 0).symm
  exact_mod_cast (smul_eq_zero.mp scalar_annihilates_ensemble).resolve_right nonzero_leading_term

/-- From the shifted constraint (82) to both equations (84) and (89).
For a proposed self-adjoint series with nonzero classical data, the selected
product is Moyal and the spectral value is forced to vanish. Adjunction gives
the right equation. This also yields the commutator hierarchy by subtraction. -/
theorem theorem_two_sided_equations_from_shifted_sector
    (C : CoefficientFamily) (admissible : ansatz_graded_field_product (gamma_axis 0) C)
    (action : DistributionAction) (extends_product : ansatz_weak_extension C action)
    (κ : PhasePoint → FourMomentum) (b : ℝ) (H : SmoothMatrixSymbol)
    (generator : ∀ z, H.val z = four_component_factor (κ z) - b • 1)
    (W : ℕ → EnsembleDistribution)
    (state_real : ∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n)
    (nonzero_leading_term : W 0 ≠ 0)
    (classical_constraint : mixed_multiplication .generator_left H (W 0) = 0)
    (ε : ℝ) (shifted_constraint :
      ansatz_weak_left_zero_sector action (H - constant_matrix ((ε : ℂ) • 1)) W) :
    ε = 0 ∧ C = moyal_family ∧ action = distribution_moyal_coefficient ∧
      ∀ n side, distribution_product_order side n H W = 0 := by
  have neutral : ansatz_constant_matrix_neutrality C := by
    obtain ⟨_, _, _, _, neutrality, _, _⟩ := admissible
    exact neutrality
  have left_equation := theorem_shifted_constraint_gives_left_spectral_equation
    C neutral action extends_product H W ε shifted_constraint
  have selected_action := lemma_graded_extension_equals_moyal _
    lemma_time_gamma_is_dirac_metric.2 C admissible action extends_product
  have spectral_value := lemma_nonzero_classical_ensemble_forces_zero_spectral_value
    H W ε nonzero_leading_term classical_constraint (by rwa [selected_action] at left_equation)
  have left_sector : ansatz_weak_left_zero_sector action H W := by
    intro n
    apply (left_equation n).trans
    rw [spectral_value, Complex.ofReal_zero]
    exact zero_smul ℂ (W n)
  obtain ⟨product, extension, equations, _⟩ := theorem_distributional_argument_from_graded_fields
    C admissible action extends_product κ b H generator W state_real left_sector
  exact ⟨spectral_value, product, extension, equations⟩

end MassShell.CompositionAndTransport
end
