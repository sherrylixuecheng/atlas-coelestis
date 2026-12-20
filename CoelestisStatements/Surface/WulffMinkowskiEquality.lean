import Mathlib

/-! SF-09 · Global affine equality from the first Wulff variation. -/
set_option autoImplicit false
namespace Coelestis.Surface
open Set Filter Topology
 theorem wulff_parallel_profile_eq_affine (f : ℝ → ℝ) (m : ℝ)
    (hConc : ConcaveOn ℝ (Ici 0) f)
    (hDeriv : HasDerivWithinAt f m (Ici 0) 0)
    (hLower : ∀ t > 0, f 0 + m * t ≤ f t) :
    ∀ t ≥ 0, f t = f 0 + m * t := by
  sorry
end Coelestis.Surface
