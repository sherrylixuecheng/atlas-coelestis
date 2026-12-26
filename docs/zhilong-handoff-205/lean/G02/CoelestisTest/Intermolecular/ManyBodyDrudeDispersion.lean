import Coelestis.Intermolecular.ManyBodyDrudeDispersion

/-!
# Tests for IM-03 · the uncoupled mode and the stability edge

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Intermolecular

open Coelestis.Intermolecular

/-- An uncoupled mode has no shift. -/
example : drudeModeShift 0 = 0 := by
  simp [drudeModeShift]

/-- At the stability edge the shift is `-1` and the cubic bound is attained. -/
example : drudeModeShift (-1) = -1 ∧
    |drudeModeShift (-1) - (-1) / 2 + (-1) ^ 2 / 8| = 3 / 8 * |(-1 : ℝ)| ^ 3 := by
  have h : drudeModeShift (-1) = -1 := by simp [drudeModeShift]
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

end CoelestisTest.Intermolecular
