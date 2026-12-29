import Coelestis.SoftMatter.TubeRangeErasure

/-! Checks for the signed walk and the complete-erasure clock. -/

set_option autoImplicit false

open scoped ENNReal

namespace Coelestis.SoftMatter

example : tubeSignedContour 3 (fun k => decide (k ≠ 1)) = 1 := by decide

example (state : TubeResetState) :
    tubeRangeErasureWait 1 state = tubeCoinPhysicalExit 2 1 state := by
  obtain ⟨hLower, hUpper⟩ := tube_range_erasure_between_exits 1 state
  exact le_antisymm hUpper hLower

end Coelestis.SoftMatter
