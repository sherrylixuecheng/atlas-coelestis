import CoelestisStatements.Surface.WulffMinkowskiEquality
import Mathlib
set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Surface
theorem wulff_parent_profile_rigidity (f : ℝ → ℝ) (m : ℝ)
    (hConc : ConcaveOn ℝ (Ici 0) f)
    (hDeriv : HasDerivWithinAt f m (Ici 0) 0)
    (hLower : ∀ t > 0, f 0 + m * t ≤ f t) :
    ∀ t ≥ 0, f t = f 0 + m * t := by
  exact wulff_parallel_profile_eq_affine f m hConc hDeriv hLower
end Coelestis.Surface
