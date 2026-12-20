import Coelestis.Electromagnetism.CherenkovLongTrack
open Filter
open MeasureTheory Real Coelestis.Spectroscopy
open scoped Topology
namespace Coelestis.Electromagnetism
/-- Above threshold the prescribed transverse long-track limit vanishes. -/
theorem cherenkov_transverse_limit_of_threshold (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun L : ℝ => L / Real.pi * ∫ u : ℝ, Real.sinc ((u - p) * L) ^ 2 * max 0 (1 - u ^ 2))
      atTop (𝓝 0) := by
  have hp2 : 1 ≤ p ^ 2 := by
    have hprod : 0 ≤ (p - 1) * (p + 1) :=
      mul_nonneg (sub_nonneg.mpr hp) (by linarith)
    nlinarith
  have hneg : 1 - p ^ 2 ≤ 0 := by linarith
  simpa [max_eq_left hneg] using cherenkov_transverse_limit p
end Coelestis.Electromagnetism
