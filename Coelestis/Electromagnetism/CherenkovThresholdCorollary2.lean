import Coelestis.Electromagnetism.CherenkovLongTrack

set_option autoImplicit false
namespace Coelestis.Electromagnetism

/-- The transverse long-track limit is zero strictly above threshold. -/
theorem cherenkov_transverse_limit_strict_threshold (p : ℝ) (hp : 1 < p) :
    Tendsto (fun L : ℝ => L / π * ∫ u : ℝ,
      sinc ((u - p) * L) ^ 2 * max 0 (1 - u ^ 2))
      atTop (𝓝 0) := by
  simpa [max_eq_left (by nlinarith [sq_nonneg (p - 1)])] using
    (cherenkov_transverse_limit p)

end Coelestis.Electromagnetism
