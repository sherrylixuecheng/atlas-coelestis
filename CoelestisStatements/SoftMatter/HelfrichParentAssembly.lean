import CoelestisStatements.SoftMatter.HelfrichRoundSphereGaussBonnet
import Mathlib
set_option autoImplicit false
namespace Coelestis.SoftMatter
theorem helfrich_parent_round_sphere (r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ))) =
      4 * Real.pi := by
  exact helfrich_round_curvature_integral r hr
end Coelestis.SoftMatter
