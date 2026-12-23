import Coelestis.Electromagnetism.CherenkovLongTrack

/-! EL-44 · Threshold and a point inside the radiation cone. -/
set_option autoImplicit false
open Filter Real
open scoped Topology
namespace Coelestis.Electromagnetism

example : Tendsto (fun L : ℝ => L / π * ∫ u : ℝ,
    sinc ((u - 1) * L) ^ 2 * max 0 (1 - u ^ 2)) atTop (𝓝 0) := by
  simpa using cherenkov_transverse_limit 1

example : Tendsto (fun L : ℝ => L / π * ∫ u : ℝ,
    sinc ((u - 1 / 2) * L) ^ 2 * max 0 (1 - u ^ 2)) atTop (𝓝 (3 / 4)) := by
  convert cherenkov_transverse_limit (1 / 2) using 2
  norm_num

end Coelestis.Electromagnetism
