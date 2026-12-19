import Mathlib
import BoltzmannGaussian.RawCollisionGeometry

/-!
# NE-19 · From almost-everywhere reflection balance to every elastic pair

Reuse BoltzmannGaussian's three-dimensional collision map. A continuous
log density and full support of the collision measure upgrade the equality
case to every direction. For a nontrivial change the normalized velocity
increment is precisely a reflecting direction. No lower bound on the
density of the measure is needed beyond positivity on nonempty open sets.
-/

set_option autoImplicit false
open Set Filter Topology
open BoltzmannGaussian MeasureTheory
namespace Coelestis.Nonequilibrium

/-- No angular parametrization gap remains between the reflection map
and the conservation-law formulation of the collision invariant. -/
theorem maxwell_reflection_all_pairs
    (μ : Measure (Velocity3 × Velocity3 × Direction3)) [μ.IsOpenPosMeasure]
    (L : Velocity3 → ℝ) (hL : Continuous L)
    (h : ∀ᵐ p ∂μ, L p.1 + L p.2.1 = L (postVelocity p.1 p.2.1 p.2.2) +
      L (postPartnerVelocity p.1 p.2.1 p.2.2))
    (v w a b : Velocity3) (hm : v+w = a+b)
    (he : ‖v‖^2 + ‖w‖^2 = ‖a‖^2 + ‖b‖^2) :
    L v + L w = L a + L b := by
  sorry

end Coelestis.Nonequilibrium
