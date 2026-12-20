import Coelestis.SoftMatter.HelfrichRoundSphereGaussBonnet
set_option autoImplicit false
namespace Coelestis.SoftMatter
/-- Human reference: Helfrich's curvature energy uses the round-sphere
Gauss--Bonnet normalization; see Helfrich, Z. Naturforsch. C 28 (1973), 693,
https://doi.org/10.1515/znc-1973-11-1209. -/
theorem helfrich_parent_round_sphere (r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ))) =
      4 * Real.pi :=
  helfrich_round_curvature_integral r hr
end Coelestis.SoftMatter
