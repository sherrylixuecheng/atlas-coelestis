import Coelestis.Surface.WulffMinkowskiEquality
set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Surface
/-- Human reference: Wulff, Z. Kristallogr. 34 (1901), 449; the formal step
uses the one-dimensional concavity rigidity under the explicit lower bound. -/
theorem wulff_parent_profile_rigidity (f : ℝ → ℝ) (m : ℝ)
    (hConc : ConcaveOn ℝ (Ici 0) f)
    (hDeriv : HasDerivWithinAt f m (Ici 0) 0)
    (hLower : ∀ t > 0, f 0 + m * t ≤ f t) :
    ∀ t ≥ 0, f t = f 0 + m * t :=
  wulff_parallel_profile_eq_affine f m hConc hDeriv hLower
end Coelestis.Surface
