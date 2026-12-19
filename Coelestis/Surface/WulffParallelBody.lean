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
  apply ConvexBody.ext
  simp only [ConvexBody.coe_add, ConvexBody.coe_smul]
  simpa only [one_smul] using (K.convex.add_smul zero_le_one ht).symm

/-- Actual Lebesgue volume of the outer parallel body, expressed as a real number. -/
theorem wulff_parallelBody_volume
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) {t : ℝ} (ht : 0 ≤ t) :
    (volume (↑(K + t • K) : Set (EuclideanSpace ℝ (Fin 3)))).toReal =
      (1 + t)^3 * (volume (K : Set (EuclideanSpace ℝ (Fin 3)))).toReal := by
  rw [wulff_parallelBody_eq_dilate K ht, ConvexBody.coe_smul,
    Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1 + t), finrank_euclideanSpace]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + t)^3)]

/-- The right derivative of the true self-expansion volume is three times the initial volume. -/
theorem wulff_parallelBody_rightDerivative (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    HasDerivWithinAt
      (fun t : ℝ => (volume (↑(K + t • K) : Set (EuclideanSpace ℝ (Fin 3)))).toReal)
      (3 * (volume (K : Set (EuclideanSpace ℝ (Fin 3)))).toReal) (Ici 0) 0 := by
  let V := (volume (K : Set (EuclideanSpace ℝ (Fin 3)))).toReal
  have hPoly : HasDerivAt (fun t : ℝ => (1 + t)^3 * V) (3 * V) 0 := by
    simpa [id] using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3).mul_const V
  exact hPoly.hasDerivWithinAt.congr
    (fun _ ht => wulff_parallelBody_volume K ht)
    (wulff_parallelBody_volume K (t := 0) le_rfl)

end Coelestis.Surface
