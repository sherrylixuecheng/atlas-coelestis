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
  sorry

/-- A level phase fixes the vector. -/
theorem qutritLevelPhase_fixes (l z : ℂ) :
    qutritLevelPhase l *ᵥ qutritPhaseVector z = qutritPhaseVector z := by
  sorry

/-- For `l³ = 1` the level phase conjugates the shift to a scalar times shift times clock power. -/
theorem qutritLevelPhase_conj_shift {l : ℂ} (hCube : l ^ 3 = 1) :
    qutritLevelPhase l * qutritShift * qutritLevelPhase (l ^ 2) =
      l ^ 2 • (qutritShift * diagonal ![1, l, l ^ 2]) := by
  sorry

/-- Conjugation followed by exchanging the last two coordinates fixes the ray. -/
theorem qutrit_antiunitary_symmetry {z : ℂ} (hUnit : z * star z = 1) :
    (fun i => star (qutritPhaseVector z (![0, 2, 1] i))) = (-star z) • qutritPhaseVector z := by
  sorry

/-- The rational phase of the catalogue vector has `z⁶ ≠ 1`. -/
theorem threeFourFive_sixth_power_ne_one : (((3 : ℂ) + 4 * Complex.I) / 5) ^ 6 ≠ 1 := by
  sorry

end Coelestis.QuantumInformation
