import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# SF-09 · Minkowski expansion of a convex Wulff body

Use Mathlib's compact nonempty convex bodies. The outer parallel body
formed by adding a nonnegative dilate of the same convex body is its
(1+t)-dilate. Haar scaling gives the actual parallel volume and its first
variation in dimension three. General Brunn–Minkowski comparison and
anisotropic boundary measure identification require separate results.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Pointwise NNReal

namespace Coelestis.Surface

/-- The outer parallel body using the same convex body as anisotropy. -/
theorem wulff_parallelBody_eq_dilate
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) {t : ℝ} (ht : 0 ≤ t) :
    K + t • K = (1 + t) • K := by
  sorry
/-- Actual Lebesgue volume of the outer parallel body, expressed as a real number. -/
theorem wulff_parallelBody_volume
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) {t : ℝ} (ht : 0 ≤ t) :
    (volume (↑(K + t • K) : Set (EuclideanSpace ℝ (Fin 3)))).toReal =
      (1 + t)^3 * (volume (K : Set (EuclideanSpace ℝ (Fin 3)))).toReal := by
  sorry
/-- The right derivative of the true self-expansion volume is three times the initial volume. -/
theorem wulff_parallelBody_rightDerivative (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    HasDerivWithinAt
      (fun t : ℝ => (volume (↑(K + t • K) : Set (EuclideanSpace ℝ (Fin 3)))).toReal)
      (3 * (volume (K : Set (EuclideanSpace ℝ (Fin 3)))).toReal) (Ici 0) 0 := by
  sorry
end Coelestis.Surface
