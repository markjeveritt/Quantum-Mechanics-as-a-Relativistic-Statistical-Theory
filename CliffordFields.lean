module
public import MassShell
import all MassShell

public section

/-!
# From the mass-shell factor to the domain of composition

Polarisation of the off-shell square gives the Clifford relations in MassShell.
A3 selects a minimal representation. We use the explicit four-component
realisation in that file. The statements below concern ordinary multiplication
before any star product has been introduced.

First we recover every matrix unit from the four Clifford generators. Then we
include all smooth scalar fields on phase space, acting as multiples of the
identity. The resulting complex algebra is exactly the one on which Eq. (40)
defines the composition problem. A projected ensemble can occupy a rank-two
sector even though the ambient fields act on all four components.
-/

namespace MassShell
open Matrix
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The common eigenspace with spin sign +1 and γ⁰γ³ sign −1 is the first axis. -/
theorem lemma_first_axis_projector :
    (1 / 4 : ℂ) • ((1 + block_spin (pauli 2)) * (1 - gamma_axis 0 * gamma_axis 3)) =
      single 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [block_spin, pauli, gamma_axis, four_component_factor, four_component_pencil,
      Matrix.mul_apply, Fin.sum_univ_four, Pi.single_apply, one_apply, single_apply]

/-- Flipping the spin, the Weyl block or both moves the first axis to any axis. -/
private def axis_flip : Fin 4 → FourByFour :=
  ![1, block_spin (pauli 0), gamma_axis 0, gamma_axis 0 * block_spin (pauli 0)]

set_option maxHeartbeats 1200000 in
private theorem lemma_axis_flip_entries (i j : Fin 4) :
    axis_flip i j 0 = (if i = j then 1 else 0) ∧
    axis_flip i 0 j = (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axis_flip, block_spin, pauli, gamma_axis, four_component_factor,
      four_component_pencil, Matrix.mul_apply, Fin.sum_univ_four, Pi.single_apply, one_apply]

/-- Independent flips of the row and column produce every matrix unit. -/
private theorem lemma_move_matrix_unit (i j : Fin 4) :
    axis_flip i * single 0 0 1 * axis_flip j = single i j 1 := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same, mul_one,
      (lemma_axis_flip_entries i r).1, (lemma_axis_flip_entries j s).2, single_apply]
    split_ifs <;> simp_all
  · intro k _ ne
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ne, zero_mul]
  · simp

/-- The explicit minimal Clifford generators generate the entire complex matrix algebra. -/
theorem theorem_clifford_generators_generate_full_matrix_algebra :
    Algebra.adjoin ℂ (Set.range gamma_axis) = ⊤ := by
  let A := Algebra.adjoin ℂ (Set.range gamma_axis)
  have generator (i : Fin 4) : gamma_axis i ∈ A := Algebra.subset_adjoin ⟨i, rfl⟩
  have spin (i j : Fin 4) : rest_spin i j ∈ A :=
    A.smul_mem (A.sub_mem (A.mul_mem (generator i) (generator j))
      (A.mul_mem (generator j) (generator i))) _
  have flip_spin : block_spin (pauli 0) ∈ A := by
    rw [← theorem_clifford_generators_give_pauli]
    exact spin 2 3
  have spin_sign : block_spin (pauli 2) ∈ A := by
    rw [← theorem_clifford_generators_give_pauli]
    exact spin 1 2
  have first_axis : single 0 0 1 ∈ A := by
    rw [← lemma_first_axis_projector]
    exact A.smul_mem (A.mul_mem (A.add_mem A.one_mem spin_sign)
      (A.sub_mem A.one_mem (A.mul_mem (generator 0) (generator 3)))) _
  have flip (i : Fin 4) : axis_flip i ∈ A := by
    fin_cases i
    · exact A.one_mem
    · exact flip_spin
    · exact generator 0
    · exact A.mul_mem (generator 0) flip_spin
  apply eq_top_iff.mpr
  intro M _
  change M ∈ A
  refine Matrix.induction_on M ?_ ?_
  · exact fun _ _ => A.add_mem
  · intro i j value
    have unit_mem := A.mul_mem (A.mul_mem (flip i) first_axis) (flip j)
    rw [lemma_move_matrix_unit] at unit_mem
    simpa [Matrix.smul_single] using A.smul_mem unit_mem value

end
end MassShell

namespace MassShell.CompositionAndTransport
noncomputable section
open scoped ContDiff

/-- Every smooth matrix field is a finite sum of scalar fields multiplying
constant matrix units. This argument uses ordinary multiplication, before a
deformed product is introduced. -/
theorem lemma_smooth_matrix_fields_from_scalar_fields_and_constants
    (fields : Subalgebra ℂ Symbol)
    (scalar_fields : ∀ f : PhasePoint → ℂ, ContDiff ℝ ∞ f →
      (fun z => f z • (1 : SpinMatrix)) ∈ fields)
    (constant_fields : ∀ A : SpinMatrix, (fun _ => A) ∈ fields) :
    smooth_matrix_algebra ≤ fields := by
  intro F smooth
  let entry (i j : Fin 4) : Symbol := fun z => Matrix.single i j (F z i j)
  have expansion : F = ∑ i, ∑ j, entry i j := by
    funext z
    simp only [Finset.sum_apply, entry]
    exact Matrix.matrix_eq_sum_single (F z)
  rw [expansion]
  apply fields.sum_mem
  intro i _
  apply fields.sum_mem
  intro j _
  have single_entry : entry i j =
      (fun z => F z i j • (1 : SpinMatrix)) * (fun _ => Matrix.single i j 1) := by
    funext z
    simp [entry, Matrix.smul_single]
  rw [single_entry]
  exact fields.mul_mem (scalar_fields _ (smooth i j)) (constant_fields _)

/-- The starting fields are the four constant Clifford generators and all
smooth scalar fields, the latter acting as multiples of the identity. -/
def clifford_and_scalar_fields : Set Symbol :=
  Set.range (fun μ => fun _ => gamma_axis μ) ∪
    {F | ∃ f : PhasePoint → ℂ, ContDiff ℝ ∞ f ∧ F = fun z => f z • (1 : SpinMatrix)}

/-- The ordinary field algebra generated by these data is precisely the domain
of F and G in Eq. (40). A11 and A12 introduce a universal formal product on it.
Nothing about the coefficients of that product is used here. -/
theorem theorem_smooth_matrix_algebra_from_clifford_generators :
    Algebra.adjoin ℂ clifford_and_scalar_fields = smooth_matrix_algebra := by
  let fields := Algebra.adjoin ℂ clifford_and_scalar_fields
  apply le_antisymm
  · -- Smoothness is preserved by addition and ordinary matrix multiplication.
    apply Algebra.adjoin_le
    rintro _ (⟨μ, rfl⟩ | ⟨f, smooth, rfl⟩)
    · exact fun _ _ => contDiff_const
    · intro i j
      exact smooth.smul (contDiff_const (c := (1 : SpinMatrix) i j))
  · -- Conversely the constant matrices in this algebra contain every matrix unit.
    let constants := fields.comap (Pi.constAlgHom ℂ PhasePoint SpinMatrix)
    have contains_generators : Algebra.adjoin ℂ (Set.range gamma_axis) ≤ constants := by
      apply Algebra.adjoin_le
      rintro _ ⟨μ, rfl⟩
      change (fun _ => gamma_axis μ) ∈ fields
      exact Algebra.subset_adjoin (Or.inl ⟨μ, rfl⟩)
    rw [theorem_clifford_generators_generate_full_matrix_algebra] at contains_generators
    apply lemma_smooth_matrix_fields_from_scalar_fields_and_constants fields
    · intro f smooth
      exact Algebra.subset_adjoin (Or.inr ⟨f, smooth, rfl⟩)
    · intro A
      exact contains_generators (show A ∈ (⊤ : Subalgebra ℂ SpinMatrix) from trivial)

end
end MassShell.CompositionAndTransport
