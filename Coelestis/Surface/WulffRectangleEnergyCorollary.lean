import Coelestis.Surface.WulffClippedRectangle
namespace Coelestis.Surface
set_option autoImplicit false
/-- The five-normal clipped rectangle has the reduced edge-energy formula. -/
theorem wulff_rectangle_energy_formula (e w n s q u v d : ℝ) :
    e * (v - d) + w * v + n * (u - d) + s * u + q * d =
      clippedRectangleEnergy (e+w) (n+s) (e+n-q) u v d :=
  clippedRectangle_weighted_edges e w n s q u v d
end Coelestis.Surface
