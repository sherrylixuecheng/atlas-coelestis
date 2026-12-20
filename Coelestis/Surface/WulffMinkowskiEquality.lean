import Coelestis.Surface.WulffVariationRigidity

/-!
# SF-09 · Global affine equality from the first Wulff variation

This assembly packages the local variation rigidity for every nonnegative offset.
The concavity, one-sided derivative, and Brunn--Minkowski lower bound are explicit
inputs. The geometric equality classification is intentionally separate.

Human route: Brunn and Minkowski's convex-body inequality, as used in Wulff's
construction (Wulff, 1901, *Zur Frage der Geschwindigkeit des Wachstums und der
Auflösung der Krystallflächen*).
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Set Filter Topology

/-- A matching initial slope forces the cube-root parallel-volume profile to be
    affine on the whole nonnegative offset ray. -/
theorem wulff_parallel_profile_eq_affine (f : ℝ → ℝ) (m : ℝ)
    (hConc : ConcaveOn ℝ (Ici 0) f)
    (hDeriv : HasDerivWithinAt f m (Ici 0) 0)
    (hLower : ∀ t > 0, f 0 + m * t ≤ f t) :
    ∀ t ≥ 0, f t = f 0 + m * t := by
  intro t ht
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · exact wulff_variation_rigidity f m hConc hDeriv hLower t htpos

end Coelestis.Surface
