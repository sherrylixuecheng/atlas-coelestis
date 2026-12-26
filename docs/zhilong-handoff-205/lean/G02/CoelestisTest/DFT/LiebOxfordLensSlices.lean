import Coelestis.DFT.LiebOxfordLensSlices

/-!
# Tests for DF-07 · touching balls and coinciding centres

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

/-- Balls that touch have zero overlap. -/
example : lensSliceVolume 2 1 = 0 := by
  rw [lensSliceVolume_eq]
  norm_num

/-- Coinciding centres give the volume of the unit ball. -/
example : lensSliceVolume 0 1 = 4 / 3 * Real.pi := by
  rw [lensSliceVolume_eq]
  ring

end CoelestisTest.DFT
