import CoelestisStatements.SoftMatter.HelfrichRoundSphereGaussBonnet
import Mathlib
set_option autoImplicit false
namespace Coelestis.SoftMatter
theorem helfrich_round_gaussian_energy (r κ : ℝ) (hr : r ≠ 0) :
    κ * (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ))) =
      4 * Real.pi * κ := by sorry
end Coelestis.SoftMatter
