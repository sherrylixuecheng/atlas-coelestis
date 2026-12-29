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

Proof by GPT-6.2 Sol medium.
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
  have scaling (a b : ℂ) : (-a / 2) ^ 3 = (-b / 2) ^ 3 ↔ a ^ 3 = b ^ 3 := by
    constructor
    · intro h
      linear_combination -8 * h
    · intro h
      linear_combination -h / 8
  have hPair : z ^ 3 * star z ^ 3 = 1 := by rw [← mul_pow, hUnit, one_pow]
  have hz : z ^ 3 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hPair
    exact zero_ne_one hPair
  have hDouble : z ^ 6 = z ^ 3 * z ^ 3 := by ring
  simp only [ne_eq, scaling, one_pow, hDouble]
  constructor
  · rintro ⟨_, _, hDistinct⟩ hSquare
    apply hDistinct
    exact mul_left_cancel₀ hz (hPair.trans hSquare.symm)
  · intro hSquare
    refine ⟨?_, ?_, fun h => hSquare (by simpa only [h] using hPair)⟩
    · intro h
      rw [← h, mul_one] at hPair
      exact hSquare (by rw [hPair, mul_one])
    · intro h
      exact hSquare (by rw [← h, mul_one])

/-- A level phase fixes the vector. -/
theorem qutritLevelPhase_fixes (l z : ℂ) :
    qutritLevelPhase l *ᵥ qutritPhaseVector z = qutritPhaseVector z := by
  funext i
  fin_cases i <;>
    simp [qutritLevelPhase, qutritPhaseVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_apply]

/-- For `l³ = 1` the level phase conjugates the shift to a scalar times shift times clock power. -/
theorem qutritLevelPhase_conj_shift {l : ℂ} (hCube : l ^ 3 = 1) :
    qutritLevelPhase l * qutritShift * qutritLevelPhase (l ^ 2) =
      l ^ 2 • (qutritShift * diagonal ![1, l, l ^ 2]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qutritLevelPhase, qutritShift, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] <;>
    first | exact hCube.symm | linear_combination hCube | linear_combination -l * hCube

/-- Conjugation followed by exchanging the last two coordinates fixes the ray. -/
theorem qutrit_antiunitary_symmetry {z : ℂ} (hUnit : z * star z = 1) :
    (fun i => star (qutritPhaseVector z (![0, 2, 1] i))) = (-star z) • qutritPhaseVector z := by
  funext i
  fin_cases i <;> simp [qutritPhaseVector, smul_eq_mul]
  exact (by simpa [mul_comm] using hUnit.symm : 1 = (starRingEnd ℂ) z * z)

/-- The rational phase of the catalogue vector has `z⁶ ≠ 1`. -/
theorem threeFourFive_sixth_power_ne_one : (((3 : ℂ) + 4 * Complex.I) / 5) ^ 6 ≠ 1 := by
  intro h
  have hRe := congrArg Complex.re h
  norm_num [pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im] at hRe

end Coelestis.QuantumInformation
