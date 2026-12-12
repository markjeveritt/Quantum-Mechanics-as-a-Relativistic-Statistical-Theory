module
public import MassShell
import all MassShell

public section

/-!
# Smooth solutions of the left zero-sector equation

The smooth state in the Section 5 implication is defined on the entire phase space.
This file determines what Ansatz 21 permits when the off-shell set is dense. It
also proves density for a regular shell and, independently, for the massive free
generator. The conclusions concern smooth coefficients only. A distribution can
be nonzero while supported on a shell of empty interior.
-/

namespace MassShell.CompositionAndTransport
open Filter
open scoped Topology

/-- A continuous matrix field killed by a generator vanishes if the generator has
a left inverse on a dense set. No continuity of the inverses is needed. -/
theorem lemma_smooth_field_vanishes_by_dense_cancellation
    (generator field : SmoothMatrixSymbol)
    (dense_invertibility : Dense {z | ∃ inverse : SpinMatrix, inverse * generator.val z = 1})
    (annihilated : generator * field = 0) :
    field = 0 := by
  have zero_at_invertible_points :
      ∀ z, (∃ inverse : SpinMatrix, inverse * generator.val z = 1) → field.val z = 0 := by
    rintro z ⟨inverse, left_inverse⟩
    have at_point : generator.val z * field.val z = 0 :=
      congrArg (fun symbol : SmoothMatrixSymbol => symbol.val z) annihilated
    calc
      field.val z = (inverse * generator.val z) * field.val z := by rw [left_inverse, one_mul]
      _ = 0 := by rw [mul_assoc, at_point, mul_zero]
  apply Subtype.ext
  funext z
  ext row column
  have entry_zero : (fun y => field.val y row column) = (fun _ => (0 : ℂ)) := by
    apply Continuous.ext_on dense_invertibility
      (field.property row column).continuous continuous_const
    intro y inverse_exists
    exact congrArg (fun matrix : SpinMatrix => matrix row column)
      (zero_at_invertible_points y inverse_exists)
  exact congrFun entry_zero z

/-- Each coefficient of the left equation has ordinary term H Wₙ. All its other
terms depend linearly on earlier coefficients, which vanish by induction. -/
theorem theorem_smooth_zero_sector_vanishes
    (product : CoefficientFamily)
    (ordinary_term : ∀ F G, product 0 F G = F * G)
    (generator : SmoothMatrixSymbol)
    (dense_invertibility : Dense {z | ∃ inverse : SpinMatrix, inverse * generator.val z = 1})
    (state : ℕ → SmoothMatrixSymbol)
    (left_zero_sector : ansatz_continues_left_zero_sector product generator state) :
    ∀ order, state order = 0 := by
  intro order
  induction order using Nat.strong_induction_on with
  | ind order earlier_zero =>
    apply lemma_smooth_field_vanishes_by_dense_cancellation generator _ dense_invertibility
    have at_order := left_zero_sector order
    rw [Finset.sum_range_succ', Nat.sub_zero, ordinary_term] at at_order
    have higher_terms_vanish :
        (∑ r ∈ Finset.range order, product (r+1) generator (state (order - (r+1)))) = 0 := by
      apply Finset.sum_eq_zero
      intro r before_order
      have bound := Finset.mem_range.mp before_order
      rw [earlier_zero (order - (r+1)) (by omega), map_zero]
    rwa [higher_terms_vanish, zero_add] at at_order

/-- Off the mass shell, (K + bI)/(κ² − b²) is a left inverse of K − bI. -/
theorem lemma_factor_has_left_inverse_off_shell
    (factor : FourMomentum →ₗ[ℝ] SpinMatrix)
    (square : ansatz_reproduces_minkowski_square factor)
    (momentum : FourMomentum) (b : ℝ)
    (off_shell : minkowski_pairing momentum momentum - b^2 ≠ 0) :
    ∃ inverse : SpinMatrix, inverse * (factor momentum - b • 1) = 1 := by
  let residual := minkowski_pairing momentum momentum - b^2
  have factorisation :
      (factor momentum + b • 1) * (factor momentum - b • 1) = residual • (1 : SpinMatrix) := by
    unfold residual
    rw [add_mul, mul_sub, mul_sub, square, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, one_mul, one_mul, mul_one, smul_smul, ← sq, sub_smul]
    abel
  use residual⁻¹ • (factor momentum + b • 1)
  rw [smul_mul_assoc, factorisation, smul_smul, inv_mul_cancel₀ off_shell, one_smul]

/-- On a regular shell the complement is dense. A function zero throughout a
neighbourhood would have zero derivative there. -/
theorem lemma_regular_shell_has_dense_complement
    (residual : PhasePoint → ℝ)
    (regular : ∀ z, residual z = 0 → fderiv ℝ residual z ≠ 0) :
    Dense {z | residual z ≠ 0} := by
  intro z
  apply mem_closure_iff_frequently.mpr
  intro no_off_shell_points
  have locally_zero : residual =ᶠ[𝓝 z] (fun _ => 0) := by
    simpa [EventuallyEq] using no_off_shell_points
  apply regular z locally_zero.eq_of_nhds
  rw [locally_zero.fderiv_eq]
  simp

/-- On a globally regular shell every smooth formal state satisfying Ansatz 21
vanishes, for any coefficient family with ordinary multiplication at order zero. -/
theorem theorem_regular_shell_forces_zero_smooth_state
    (factor : FourMomentum →ₗ[ℝ] SpinMatrix)
    (square : ansatz_reproduces_minkowski_square factor)
    (momentum : PhasePoint → FourMomentum) (b : ℝ)
    (regular : ∀ z, minkowski_pairing (momentum z) (momentum z) - b^2 = 0 →
      fderiv ℝ (fun y => minkowski_pairing (momentum y) (momentum y) - b^2) z ≠ 0)
    (generator : SmoothMatrixSymbol)
    (generator_form : ∀ z, generator.val z = factor (momentum z) - b • 1)
    (product : CoefficientFamily)
    (ordinary_term : ∀ F G, product 0 F G = F * G)
    (state : ℕ → SmoothMatrixSymbol)
    (left_zero_sector : ansatz_continues_left_zero_sector product generator state) :
    ∀ order, state order = 0 := by
  apply theorem_smooth_zero_sector_vanishes product ordinary_term generator _ state left_zero_sector
  apply (lemma_regular_shell_has_dense_complement
    (fun y => minkowski_pairing (momentum y) (momentum y) - b^2) regular).mono
  intro z off_shell
  change ∃ inverse : SpinMatrix, inverse * generator.val z = 1
  rw [generator_form]
  exact lemma_factor_has_left_inverse_off_shell factor square (momentum z) b off_shell

/-- At a point of the massive free shell the radial derivative of p² − b² is 2b².
This supplies regularity on either sheet, including at zero spatial momentum. -/
theorem lemma_massive_free_shell_is_regular (b : ℝ) (nonzero_mass : b ≠ 0)
    (z : PhasePoint) (on_shell : free_shell_function b z = 0) :
    fderiv ℝ (free_shell_function b) z ≠ 0 := by
  let rescale : ℝ → PhasePoint := fun t => (z.1, t • z.2)
  have at_one : rescale 1 = z := by simp [rescale]
  have mass_square : minkowski_pairing z.2 z.2 = b^2 := sub_eq_zero.mp on_shell
  have along_radius : free_shell_function b ∘ rescale = fun t => t^2 * b^2 - b^2 := by
    funext t
    rw [← mass_square]
    simp only [Function.comp_apply, free_shell_function, rescale, minkowski_pairing,
      Pi.smul_apply, smul_eq_mul]
    unfold minkowski_pairing at mass_square
    rw [← mass_square]
    ring
  have radial_derivative : deriv (free_shell_function b ∘ rescale) 1 = 2 * b^2 := by
    rw [along_radius]
    have power_rule := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (b^2)).sub_const (b^2)
    simp [power_rule.deriv]
  have smooth_residual : Differentiable ℝ (free_shell_function b) := by
    unfold free_shell_function minkowski_pairing
    fun_prop
  have smooth_rescaling : Differentiable ℝ rescale := by
    unfold rescale
    fun_prop
  intro derivative_zero
  rw [← fderiv_apply_one_eq_deriv, fderiv_comp _ (smooth_residual _) (smooth_rescaling _),
    at_one, derivative_zero] at radial_derivative
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 nonzero_mass)) radial_derivative.symm

/-- For the repository's massive free generator, the Moyal left zero-sector
equation alone forces the full smooth series to vanish coefficient by coefficient. -/
theorem corollary_smooth_free_moyal_state_vanishes
    (b : ℝ) (nonzero_mass : b ≠ 0) (state : ℕ → SmoothMatrixSymbol)
    (left_zero_sector : ansatz_continues_left_zero_sector moyal_family (free_generator b) state) :
    ∀ order, state order = 0 := by
  obtain ⟨_, _, _, _, _, ordinary_term, _⟩ := theorem_moyal_admissible
  exact theorem_regular_shell_forces_zero_smooth_state four_component_factor
    theorem_four_components_are_sufficient Prod.snd b
    (lemma_massive_free_shell_is_regular b nonzero_mass) (free_generator b)
    (fun _ => rfl) moyal_family ordinary_term state left_zero_sector

end MassShell.CompositionAndTransport
