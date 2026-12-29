import Coelestis.Plasma.PenroseWaterbagAxisThreshold

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

private def innerEdge (i : Fin 2) : ℝ := if i = 0 then 2 else 6
private def outerEdge (i : Fin 2) : ℝ := if i = 0 then 4 else 12
private def bandHeight (i : Fin 2) : ℝ := if i = 0 then 1 else 3

-- Two disjoint symmetric pairs satisfy the theorem's assumptions. At the
-- threshold k² = 1, the strict imaginary-axis condition excludes growth.
example : ¬ ∃ η : ℝ, 0 < η ∧ (∑ i,
    waterbagDielectricResponse (innerEdge i) (outerEdge i) (bandHeight i)
      ((η : ℂ) * Complex.I)) = 1 := by
  have hCriterion := penrose_waterbag_mixture_imaginary_iff innerEdge outerEdge bandHeight
    12 1 (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [innerEdge])
    (by intro i; fin_cases i <;> norm_num [innerEdge, outerEdge])
    (by intro i; fin_cases i <;> norm_num [bandHeight])
    (by intro i; fin_cases i <;> norm_num [outerEdge])
  intro hRoot
  have hThreshold := hCriterion.mp (by simpa only [Complex.ofReal_one, one_pow] using hRoot)
  norm_num [Fin.sum_univ_two, innerEdge, outerEdge, bandHeight] at hThreshold

-- At η = 2 the real response is above the root level 1/4.
example : (penroseThreeBandResponse (2 * Complex.I)).re = 22 / 85 := by
  norm_num [penroseThreeBandResponse, waterbagDielectricResponse, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_im]

end CoelestisTest.Plasma
