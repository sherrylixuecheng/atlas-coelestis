import Coelestis.Electromagnetism.CherenkovThresholdCorollary
set_option autoImplicit false
open Filter
open MeasureTheory Real Coelestis.Spectroscopy
open scoped Topology
namespace Coelestis.Electromagnetism
/-- In the prescribed Green-field track model, the normalized transverse spectrum vanishes at and below threshold. -/
theorem cherenkov_below_threshold_limit (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun L : ℝ => L / Real.pi * ∫ u : ℝ, Real.sinc ((u - p) * L) ^ 2 * max 0 (1 - u ^ 2))
      atTop (𝓝 0) :=
  cherenkov_transverse_limit_of_threshold p hp
end Coelestis.Electromagnetism
