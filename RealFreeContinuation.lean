module
public import WeakAdjoint
public import FreeShellExistence
import all MassShell
import all WeakAdjoint

/-!
# Dirac self-adjoint continuations of massive free ensembles

The reality condition after Eq. (41) applies to every coefficient of the formal
series. The free existence theorem initially produces a complex solution. We
average that solution with its Dirac adjoint to preserve the given real datum
and obtain a self-adjoint solution at every order.

For a self-adjoint leading distribution, the left classical shell equation and
free transport are necessary and sufficient. The final theorem combines this
criterion with existence and uniqueness of the product and its weak extension.
Here m denotes the mass parameter in K(p) − mI. With physical momentum p
it equals the physical mass times c, after dividing the free generator by c.
-/

public section
noncomputable section
namespace MassShell.CompositionAndTransport
open FreeShellRadial
set_option maxHeartbeats 2000000

/-- Equality after doubling implies equality on every test. This lets us use
additivity alone when taking the mean of a series and its Dirac adjoint. -/
private theorem lemma_cancel_doubling (X Y : EnsembleDistribution)
    (eq : X + X = Y + Y) : X = Y := by
  ext i j φ
  have h := congrArg (fun W : EnsembleDistribution => W i j φ) eq
  change X i j φ + X i j φ = Y i j φ + Y i j φ at h
  linear_combination h / 2

/-- Symmetrise a two-sided solution. Reality of the prescribed leading datum
ensures that this operation leaves it unchanged. -/
theorem theorem_real_free_continuation (m : ℝ) (hm : m ≠ 0) (F : EnsembleDistribution)
    (real_data : weak_dirac_adjoint (gamma_axis 0) F = F)
    (shell : ∀ side, mixed_multiplication side (free_generator m) F = 0)
    (transport : ∀ i j, transportOp (F i j) = 0) :
    ∃ W : ℕ → EnsembleDistribution, W 0 = F ∧
      (∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n) ∧
      (∀ n side, distribution_product_order side n (free_generator m) W = 0) := by
  obtain ⟨U, initial, solves⟩ := (free_continuation_iff m hm F).mpr ⟨shell, transport⟩
  let J := gamma_axis 0
  let adj := weak_adjoint_additive J
  let H := free_generator m
  obtain ⟨hermitian, square⟩ := lemma_time_gamma_is_dirac_metric
  have generator_real : dirac_adjoint J H = H :=
    lemma_real_generator_is_dirac_self_adjoint (fun z => z.2) m H (fun _ => rfl)
  -- Taking the adjoint of the right equation gives the left equation for V.
  let V := fun n => adj (U n)
  have adjoint_solves_left (n : ℕ) : distribution_product_order .generator_left n H V = 0 := by
    have adjoint_of_right := congrArg adj (solves n .generator_right)
    unfold distribution_product_order at adjoint_of_right ⊢
    rw [map_sum, map_zero] at adjoint_of_right
    refine Eq.trans (Finset.sum_congr rfl ?_) adjoint_of_right
    intro k _
    have reversed := lemma_weak_moyal_adjoint_sandwich J hermitian square H k (U (n-k))
    rw [generator_real] at reversed
    have involution := lemma_weak_dirac_adjoint_twice J hermitian square
      (distribution_moyal_coefficient .generator_left k H (V (n-k)))
    exact involution.symm.trans (congrArg adj reversed)
  -- W is the coefficientwise mean of U and V. It obeys the same linear equation.
  let W := fun n => (1/2 : ℂ) • (U n + V n)
  have twice_mean (n : ℕ) : W n + W n = U n + V n := by
    unfold W
    ext i j φ
    let z := (U n + V n) i j φ
    change (1/2 : ℂ) * z + (1/2 : ℂ) * z = z
    ring
  have real_series (n : ℕ) : adj (W n) = W n := by
    apply lemma_cancel_doubling
    rw [← map_add, twice_mean, map_add]
    have reverse : adj (V n) = U n := lemma_weak_dirac_adjoint_twice J hermitian square _
    rw [reverse, add_comm]
  have left (n : ℕ) : distribution_product_order .generator_left n H W = 0 := by
    apply lemma_cancel_doubling
    have zero : (0 : EnsembleDistribution) + 0 =
        distribution_product_order .generator_left n H U +
        distribution_product_order .generator_left n H V :=
      congrArg₂ (· + ·) (solves n .generator_left).symm (adjoint_solves_left n).symm
    rw [zero]
    unfold distribution_product_order
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    let A := distribution_moyal_coefficient .generator_left k H
    have add (X Y : EnsembleDistribution) : A (X+Y) = A X + A Y := by
      have h := lemma_weak_map_sub (lemma_moyal_action_is_weak .generator_left k H) (X+Y) Y
      rw [add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm
    exact (add _ _).symm.trans ((congrArg A (twice_mean _)).trans (add _ _))
  -- At this point the left constraint and reality imply the right constraint.
  have right := (theorem_left_sector_implies_right_and_preservation J hermitian square
    H W generator_real real_series left).1
  refine ⟨W, ?_, real_series, ?_⟩
  · apply lemma_cancel_doubling
    rw [twice_mean, show V 0 = F from (congrArg adj initial).trans real_data, initial]
  · intro n side
    cases side
    · exact left n
    · exact right n

/-- A single classical shell equation suffices for self-adjoint free data.
The right shell equation follows by adjunction at order zero. Free transport
is necessary and sufficient for extending those data to all orders. -/
theorem theorem_real_free_continuation_iff
    (m : ℝ) (hm : m ≠ 0) (F : EnsembleDistribution) :
    (∃ W : ℕ → EnsembleDistribution, W 0 = F ∧
      (∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n) ∧
      (∀ n side, distribution_product_order side n (free_generator m) W = 0)) ↔
    weak_dirac_adjoint (gamma_axis 0) F = F ∧
    mixed_multiplication .generator_left (free_generator m) F = 0 ∧
    ∀ i j, transportOp (F i j) = 0 := by
  constructor
  · rintro ⟨W, initial, real_state, solves⟩
    obtain ⟨shell, transport⟩ := (free_continuation_iff m hm F).mp ⟨W, initial, solves⟩
    exact ⟨by rw [← initial, real_state], shell .generator_left, transport⟩
  · rintro ⟨real_data, left, transport⟩
    apply theorem_real_free_continuation m hm F real_data _ transport
    intro side
    cases side with
    | generator_left => exact left
    | generator_right =>
      let J := gamma_axis 0
      obtain ⟨hermitian, square⟩ := lemma_time_gamma_is_dirac_metric
      have real_generator := lemma_real_generator_is_dirac_self_adjoint
        (fun z => z.2) m (free_generator m) (fun _ => rfl)
      have adjoint := theorem_weak_moyal_adjoint J hermitian square (free_generator m) 0 F
      rw [lemma_distribution_order_zero, lemma_distribution_order_zero, left,
        real_generator, real_data] at adjoint
      exact adjoint.symm.trans (map_zero (weak_adjoint_additive J))

/-- Section 5 for the massive free generator. Start with the field assumptions,
a weak extension and compatible classical data. The series and its left spectral
constraint (A21) are constructed here. The distributional argument then yields
both equations of (89) and the preservation hierarchy (A20). -/
theorem corollary_real_free_ensemble_from_graded_fields
    (C : CoefficientFamily) (admissible : ansatz_graded_field_product (gamma_axis 0) C)
    (action : DistributionAction) (extends_product : ansatz_weak_extension C action)
    (m : ℝ) (hm : m ≠ 0) (F : EnsembleDistribution)
    (real_data : weak_dirac_adjoint (gamma_axis 0) F = F)
    (left_shell : mixed_multiplication .generator_left (free_generator m) F = 0)
    (transport : ∀ i j, transportOp (F i j) = 0) :
    ∃ W : ℕ → EnsembleDistribution, W 0 = F ∧
      (∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n) ∧
      ansatz_weak_left_zero_sector action (free_generator m) W ∧
      C = moyal_family ∧ action = distribution_moyal_coefficient ∧
      (∀ n side, distribution_product_order side n (free_generator m) W = 0) ∧
      (∀ n, distribution_product_order .generator_left n (free_generator m) W -
        distribution_product_order .generator_right n (free_generator m) W = 0) := by
  obtain ⟨W, initial, real_series, solves⟩ :=
    (theorem_real_free_continuation_iff m hm F).mpr ⟨real_data, left_shell, transport⟩
  -- Agreement on smooth densities and the weak action determine the action on W.
  have selected_action := lemma_graded_extension_equals_moyal _
    lemma_time_gamma_is_dirac_metric.2 C admissible action extends_product
  have left_sector : ansatz_weak_left_zero_sector action (free_generator m) W := by
    rw [selected_action]
    exact fun n => solves n .generator_left
  refine ⟨W, initial, real_series, left_sector, ?_⟩
  exact theorem_distributional_argument_from_graded_fields C admissible action extends_product
    (fun z => z.2) m (free_generator m) (fun _ => rfl) W real_series left_sector

/-- For compatible massive free data, the product and weak action are unique.
The resulting series exists. Different higher coefficients may have the same
leading term, so the innermost quantifier is an ordinary existence claim.

Neither the proposed action nor a series satisfying A20 or A21 is an input. -/
theorem theorem_unique_product_and_action_with_real_free_continuation
    (m : ℝ) (hm : m ≠ 0) (F : EnsembleDistribution)
    (real_data : weak_dirac_adjoint (gamma_axis 0) F = F)
    (left_shell : mixed_multiplication .generator_left (free_generator m) F = 0)
    (transport : ∀ i j, transportOp (F i j) = 0) :
    ∃! C, ansatz_graded_field_product (gamma_axis 0) C ∧
      ∃! action, ansatz_weak_extension C action ∧
        ∃ W : ℕ → EnsembleDistribution, W 0 = F ∧
          (∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n) ∧
          ansatz_weak_left_zero_sector action (free_generator m) W ∧
          C = moyal_family ∧ action = distribution_moyal_coefficient ∧
          (∀ n side, distribution_product_order side n (free_generator m) W = 0) ∧
          (∀ n, distribution_product_order .generator_left n (free_generator m) W -
            distribution_product_order .generator_right n (free_generator m) W = 0) := by
  have square := lemma_time_gamma_is_dirac_metric.2
  obtain ⟨C, admissible, unique_product⟩ :=
    theorem_exists_unique_graded_field_product (gamma_axis 0) square
  obtain ⟨action, extends_product, unique_action⟩ :=
    theorem_exists_unique_weak_extension (gamma_axis 0) square C admissible
  refine ⟨C, ⟨admissible, ?_⟩, fun other evidence => unique_product other evidence.1⟩
  refine ⟨action, ⟨extends_product, ?_⟩, fun other evidence => unique_action other evidence.1⟩
  exact corollary_real_free_ensemble_from_graded_fields C admissible action extends_product
    m hm F real_data left_shell transport

end MassShell.CompositionAndTransport
end
