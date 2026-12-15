import Coelestis.VibrationRotation.Dunham

/-! Regression checks for the truncated rotating-vibrator model (VR-09). -/

namespace Coelestis.VibrationRotation

private noncomputable def terms : DunhamQuadratic := ⟨5, 12, 3, -1, -1 / 2, -1 / 8⟩

/-- The nonzero centrifugal-distortion and coupling terms affect the line spacing. -/
example : dunhamTerm terms 1 2 - dunhamTerm terms 1 1 = 5 := by
  norm_num [dunhamTerm, terms]

/-- The same rotational line shifts down by two energy units in the next band. -/
example : (dunhamTerm terms 2 2 - dunhamTerm terms 2 1) -
    (dunhamTerm terms 1 2 - dunhamTerm terms 1 1) = -2 := by
  rw [dunham_mixed_spacing terms 1 1]
  norm_num [terms]

end Coelestis.VibrationRotation
