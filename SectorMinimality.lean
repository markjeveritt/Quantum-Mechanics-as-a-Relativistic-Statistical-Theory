module
public import WeakAdjoint
import all WeakAdjoint
import all MassShell

/-!
# Does all-order preservation select the zero sector?

Take a spacetime-homogeneous ensemble concentrated at one massive rest momentum.
Use the unnormalised selected projector I + γ⁰ at order zero and the identity
at order one. The identity also populates the opposite sector. Both coefficients
commute with the generator and are Dirac self-adjoint, yet A21 fails at order one.
The example tests the converse of the implication proved in WeakAdjoint.lean.
-/

public section
namespace MassShell.CompositionAndTransport
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

private theorem constant_on_shell (side : ProductSide) (p : Coordinates) (M ρ : SpinMatrix) :
    mixed_multiplication side (constant_matrix M) (shell_ensemble p ρ) =
      shell_ensemble p (match side with
        | .generator_left => M * ρ
        | .generator_right => ρ * M) := by
  ext r s φ
  have term (i j a c : Fin 4) :
      smooth_times_distribution ((constant_matrix M).property i j) (shell_ensemble p ρ a c) φ =
        (ρ a c * M i j) * plane_distribution p φ := by
    change ρ a c * plane_distribution p _ = _
    rw [lemma_plane_test, lemma_plane_test]
    change ρ a c * (∫ x, φ (x,p) * M i j ∂spacetime_measure) = _
    rw [integral_mul_const]
    ring
  cases side <;> simp only [mixed_multiplication, Matrix.of_apply, sum_apply, term] <;>
    change _ = (∑ k : Fin 4, _ * _) * plane_distribution p φ <;>
    rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- On a fixed-momentum ensemble, adjunction acts on the internal matrix alone. -/
theorem lemma_dirac_adjoint_on_shell_ensemble (p : Coordinates) (metric ρ : SpinMatrix) :
    weak_dirac_adjoint metric (shell_ensemble p ρ) =
      shell_ensemble p (metric * ρ.conjTranspose * metric) := by
  have hermitian : weak_hermitian_transpose (shell_ensemble p ρ) =
      shell_ensemble p ρ.conjTranspose := by
    ext i j φ
    change conj (ρ j i * plane_distribution p (conjugate_test φ)) =
      conj (ρ j i) * plane_distribution p φ
    rw [map_mul, lemma_plane_test, lemma_plane_test, ← integral_conj]
    have cancel (x : Coordinates) : conj (conjugate_test φ (x,p)) = φ (x,p) := by
      change conj (conj (φ (x,p))) = _
      simp
    simp only [cancel]
  unfold weak_dirac_adjoint weak_block left_multiply right_multiply
  rw [hermitian, constant_on_shell, constant_on_shell]

/-- At every order only ordinary matrix multiplication survives for these data. -/
private theorem rest_product (b : ℝ) (p : Coordinates) (ρ : ℕ → SpinMatrix)
    (n : ℕ) (side : ProductSide) :
    distribution_product_order side n (free_generator b) (fun j => shell_ensemble p (ρ j)) =
      shell_ensemble p (match side with
        | .generator_left => (four_component_factor p - b • 1) * ρ n
        | .generator_right => ρ n * (four_component_factor p - b • 1)) := by
  unfold distribution_product_order
  rw [Finset.sum_range_succ', Nat.sub_zero, lemma_distribution_order_zero,
    lemma_generator_on_shell_ensemble]
  have higher_terms_vanish :
      (∑ k ∈ Finset.range n, distribution_moyal_coefficient side (k+1) (free_generator b)
        (shell_ensemble p (ρ (n - (k+1))))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact theorem_homogeneous_mixed_coefficients_vanish side k _ _
      (lemma_free_generator_momentum_only b) (lemma_homogeneous_shell _ _)
  rw [higher_terms_vanish, zero_add]
  cases side <;> rfl

/-- Even for a self-adjoint series with nonzero data satisfying both ordinary
shell equations, A20 allows a first correction outside the selected zero sector. -/
theorem theorem_preservation_does_not_select_zero_sector (b : ℝ) (positive_mass : 0 < b) :
    ∃ W : ℕ → EnsembleDistribution, W 0 ≠ 0 ∧
      (∀ side, mixed_multiplication side (free_generator b) (W 0) = 0) ∧
      (∀ n, weak_dirac_adjoint (gamma_axis 0) (W n) = W n) ∧
      (∀ n, distribution_product_order .generator_left n (free_generator b) W -
        distribution_product_order .generator_right n (free_generator b) W = 0) ∧
      distribution_product_order .generator_left 1 (free_generator b) W ≠ 0 := by
  let p : Coordinates := b • Pi.single 0 1
  let J := gamma_axis 0
  let ρ : ℕ → SpinMatrix := fun n => if n = 0 then 1 + J else if n = 1 then 1 else 0
  have pencil : four_component_factor p = b • J := map_smul four_component_factor b _
  have entry_zero : J 0 0 = 0 := by
    simp [J, gamma_axis, four_component_factor, four_component_pencil]
  have hermitian : J.conjTranspose = J := lemma_time_gamma_is_dirac_metric.1
  have square : J * J = 1 := lemma_time_gamma_is_dirac_metric.2
  have commutes (n : ℕ) : (four_component_factor p - b • 1) * ρ n =
      ρ n * (four_component_factor p - b • 1) := by
    rw [pencil, ← smul_sub, smul_mul_assoc, mul_smul_comm]
    unfold ρ
    split_ifs <;> simp [sub_mul, mul_sub, mul_add, add_mul, square, add_comm]
  refine ⟨fun n => shell_ensemble p (ρ n), ?_, ?_, ?_, ?_, ?_⟩
  · intro vanishes
    have entry := congrArg (fun M : EnsembleDistribution => M 0 0) vanishes
    change ρ 0 0 0 • plane_distribution p = 0 at entry
    have leading : ρ 0 0 0 = 1 := by simp [ρ, entry_zero]
    rw [leading, one_smul] at entry
    exact lemma_plane_distribution_nonzero p entry
  · intro side
    have killed : (four_component_factor p - b • 1) * ρ 0 = 0 := by
      rw [pencil, ← smul_sub, smul_mul_assoc]
      simp [ρ, sub_mul, mul_add, square]
    rw [lemma_generator_on_shell_ensemble]
    cases side <;> simp only [← commutes, killed] <;> ext i j φ <;> simp [shell_ensemble]
  · intro n
    rw [lemma_dirac_adjoint_on_shell_ensemble]
    apply congrArg (shell_ensemble p)
    change J * (ρ n).conjTranspose * J = ρ n
    unfold ρ
    split_ifs <;> simp [hermitian, square, mul_add, add_mul, add_comm]
  · intro n
    rw [rest_product, rest_product, commutes, sub_self]
  · rw [rest_product]
    intro vanishes
    have entry := congrArg (fun M : EnsembleDistribution => M 0 0) vanishes
    change ((four_component_factor p - b • 1) * ρ 1) 0 0 • plane_distribution p = 0 at entry
    have opposite : ((four_component_factor p - b • 1) * ρ 1) 0 0 = -(b : ℂ) := by
      simp [ρ, pencil, entry_zero, Complex.real_smul]
    rw [opposite] at entry
    exact (smul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr positive_mass.ne'))
      (lemma_plane_distribution_nonzero p)) entry

end
end MassShell.CompositionAndTransport
