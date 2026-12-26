import Coelestis.DFT.MullerFractionalOccupation

/-!
# Tests for DF-36 · the witness is not idempotent

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

/-- The witness violates exactly the removed hypothesis. -/
example : quarterOccupation * quarterOccupation ≠ quarterOccupation := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [quarterOccupation, Matrix.mul_apply] at h00
  norm_num at h00

end CoelestisTest.DFT
