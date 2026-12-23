import Coelestis.Electromagnetism.CherenkovGreenFarField

/-! EL-44 · On-axis distance and its exact residual phase in the far field. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Filter
open scoped Topology

example : cherenkovTrackDistance 3 1 1 = 2 := by
  unfold cherenkovTrackDistance
  rw [show (3 - 1 * 1) ^ 2 + (1 - 1 ^ 2) * 1 ^ 2 = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

example : Tendsto (fun R => cherenkovTrackDistance R 1 1 - R) atTop (𝓝 (-1)) := by
  simpa using (cherenkov_track_distance_tendsto 1 1 (by norm_num)).2

end CoelestisTest.Electromagnetism
