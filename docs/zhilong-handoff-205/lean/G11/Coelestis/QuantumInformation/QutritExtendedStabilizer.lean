import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# QI-56 · Clifford symmetries of the family `(0, 1, -z)` with `|z| = 1`

The nontrivial Weyl overlaps of `(0, 1, -z) / √2` are, up to cube roots of unity, `-1/2`,
`-conj z / 2` and `-z / 2`. Their cubes separate the three values of the shift label exactly when
`z ^ 6 ≠ 1`, which is the step that bounds the stabilizer. The three diagonal symmetries
`diag(l, 1, 1)` with `l³ = 1` conjugate the shift matrix to a Weyl matrix, and exchanging the last
two coordinates after complex conjugation is an additional antiunitary symmetry. The value
`z = (3 + 4 i) / 5` satisfies the separation condition.

The correspondence between complex Clifford matrices and affine maps of `(ZMod 3)²`, needed for the
upper bounds three and six, is in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

/-- The shift `e_j ↦ e_{j+1}` on three levels. -/
noncomputable def qutritShift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The unnormalized vector `(0, 1, -z)`. -/
noncomputable def qutritPhaseVector (z : ℂ) : Fin 3 → ℂ := ![0, 1, -z]

/-- The diagonal matrix `diag(l, 1, 1)`. -/
noncomputable def qutritLevelPhase (l : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![l, 1, 1]

/-- Cubed overlaps with labels zero, one and two are pairwise different exactly when `z⁶ ≠ 1`. -/
theorem overlap_cubes_separate_iff {z : ℂ} (hUnit : z * star z = 1) :
    ((-1 / 2 : ℂ) ^ 3 ≠ (-star z / 2) ^ 3 ∧ (-1 / 2 : ℂ) ^ 3 ≠ (-z / 2) ^ 3 ∧
      (-star z / 2) ^ 3 ≠ (-z / 2) ^ 3) ↔ z ^ 6 ≠ 1 := by
  have hCube : z ^ 3 * star z ^ 3 = 1 := by rw [← mul_pow, hUnit, one_pow]
  constructor
  · rintro ⟨-, -, h⟩ hSix
    apply h
    have hEq : star z ^ 3 = z ^ 3 := by
      linear_combination (-(star z ^ 3)) * hSix + z ^ 3 * hCube
    linear_combination (-1 / 8 : ℂ) * hEq
  · intro hSix
    refine ⟨fun h => hSix ?_, fun h => hSix ?_, fun h => hSix ?_⟩
    · have hOne : star z ^ 3 = 1 := by linear_combination (8 : ℂ) * h
      have hz : z ^ 3 = 1 := by rwa [hOne, mul_one] at hCube
      linear_combination (z ^ 3 + 1) * hz
    · have hz : z ^ 3 = 1 := by linear_combination (8 : ℂ) * h
      linear_combination (z ^ 3 + 1) * hz
    · have hEq : z ^ 3 = star z ^ 3 := by linear_combination (8 : ℂ) * h
      linear_combination z ^ 3 * hEq + hCube

/-- A level phase fixes the vector. -/
theorem qutritLevelPhase_fixes (l z : ℂ) :
    qutritLevelPhase l *ᵥ qutritPhaseVector z = qutritPhaseVector z := by
  ext i
  fin_cases i <;> simp [qutritLevelPhase, qutritPhaseVector, Matrix.mulVec_diagonal]

/-- For `l³ = 1` the level phase conjugates the shift to a scalar times shift times clock power. -/
theorem qutritLevelPhase_conj_shift {l : ℂ} (hCube : l ^ 3 = 1) :
    qutritLevelPhase l * qutritShift * qutritLevelPhase (l ^ 2) =
      l ^ 2 • (qutritShift * diagonal ![1, l, l ^ 2]) := by
  have hFour : l ^ 2 * l ^ 2 = l := by linear_combination l * hCube
  have hThree : l ^ 2 * l = 1 := by linear_combination hCube
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qutritLevelPhase, qutritShift, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, hFour, hThree]

/-- Conjugation followed by exchanging the last two coordinates fixes the ray. -/
theorem qutrit_antiunitary_symmetry {z : ℂ} (hUnit : z * star z = 1) :
    (fun i => star (qutritPhaseVector z (![0, 2, 1] i))) = (-star z) • qutritPhaseVector z := by
  have hUnit' : star z * z = 1 := by rw [mul_comm, hUnit]
  ext i
  fin_cases i <;> simp [qutritPhaseVector]
  simpa using hUnit'.symm

/-- The rational phase of the catalogue vector has `z⁶ ≠ 1`. -/
theorem threeFourFive_sixth_power_ne_one : (((3 : ℂ) + 4 * Complex.I) / 5) ^ 6 ≠ 1 := by
  intro h
  have hPow : ((3 : ℂ) + 4 * Complex.I) ^ 6 = 11753 - 10296 * Complex.I := by
    have hSq : ((3 : ℂ) + 4 * Complex.I) ^ 2 = -7 + 24 * Complex.I := by
      linear_combination (16 : ℂ) * Complex.I_sq
    calc ((3 : ℂ) + 4 * Complex.I) ^ 6 = (((3 : ℂ) + 4 * Complex.I) ^ 2) ^ 3 := by ring
      _ = (-7 + 24 * Complex.I) ^ 3 := by rw [hSq]
      _ = 11753 - 10296 * Complex.I := by
          linear_combination (13824 * Complex.I - 12096) * Complex.I_sq
  rw [div_pow, hPow, div_eq_one_iff_eq (by norm_num)] at h
  have hIm := congrArg Complex.im h
  norm_num at hIm

end Coelestis.QuantumInformation
