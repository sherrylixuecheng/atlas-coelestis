import Coelestis.Surface.WulffClippedRectangle
namespace Coelestis.Surface
set_option autoImplicit false
/-- The first variation of the clipped-rectangle area is its edge energy. -/
theorem clippedRectangle_area_first_variation (a b c u v d : ℝ) :
    clippedRectangleArea (u + a) (v + b) (d + c) - clippedRectangleArea u v d =
      clippedRectangleEnergy a b c u v d + clippedRectangleArea a b c := by
  simpa using clippedRectangle_parallel_area a b c u v d 1
end Coelestis.Surface
