import CoelestisStatements.Elasticity.EshelbyEllipsoidPotentialGradient
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# EA-80 · Far field of the triaxial ellipsoid confocal potential

All three semiaxes are positive. For an exterior point, the actual
cutoff is the positive root of the confocal unit-level equation.
Writing the level deficit as a weighted sum of reciprocals above that
root gives two elementary integrable bounds. The root is within a fixed
squared-semiaxis bound of the squared Euclidean radius. The normalized
potential therefore has leading coefficient one third of the semiaxis
product, uniformly in the direction of escape. This concerns the
confocal integral of EA-76. Volume identification and the elastic
transmission problem are outside its scope. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- Two-sided exterior bounds at the actual positive confocal cutoff. -/
theorem eshelby_exterior_confocal_far_bounds (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : 1 < eshelbyConfocalLevel a x 0) :
    let t := eshelbyExteriorConfocalParameter a x
    let B := ∑ i, a i ^ 2
    let C := (∏ i, a i) / 3
    C / Real.sqrt (t + B) ≤ eshelbyEllipsoidConfocalPotential a x ∧
      eshelbyEllipsoidConfocalPotential a x ≤ C / Real.sqrt t := by
  sorry

/-- The confocal integral has the same normalized inverse-radius coefficient in every direction. -/
theorem eshelby_ellipsoid_confocal_far_coefficient (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun x : Fin 3 → ℝ =>
      Real.sqrt (∑ i, x i ^ 2) * eshelbyEllipsoidConfocalPotential a x)
      (cocompact (Fin 3 → ℝ)) (𝓝 ((∏ i, a i) / 3)) := by
  sorry

end Coelestis.Elasticity
