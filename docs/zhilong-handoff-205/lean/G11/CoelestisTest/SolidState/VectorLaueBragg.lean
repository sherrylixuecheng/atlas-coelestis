import Coelestis.SolidState.VectorLaueBragg

/-!
Backscattering on the line: `k = -1`, `G = 2` is elastic.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState
open scoped RealInnerProductSpace

/-- One-dimensional backscattering. -/
example : ‖(-1 : ℝ) + 2‖ = ‖(-1 : ℝ)‖ := by norm_num

/-- Its glancing sine is one. -/
example : |⟪(-1 : ℝ), (2 : ℝ)⟫| / (‖(-1 : ℝ)‖ * ‖(2 : ℝ)‖) = 1 := by
  rw [elastic_glancing_sine (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Coelestis.SolidState.Test
