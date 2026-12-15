import Coelestis.Analytical.IsotopeDilution

/-!
# Tests for AN-09 · Isotope dilution analysis

1. **The hypotheses can hold together** (the statements are not vacuous): a sample of ratio
   `Rx = 1` and a spike of ratio `Rs = 9`, both with reference-isotope abundance `θ = 1/2`,
   one unit of each; a radiotracer of mass `1` and specific activity `100` diluted by mass `3`,
   with a recovered portion of mass `2` carrying activity `50`.
2. **Known answers for the stable-isotope form**: the blend ratio is `5`, the dilution equation
   returns `Nx = 1` from `Rb = 5`, and with unequal abundances (`θx = 1/4`, `θs = 1/2`) it
   returns `Nx = 2` from that same blend.
3. **Known answers for the error magnification** with `Rx = 1`, `Rs = 9`: its value at the
   geometric mean `√9 = 3` is `2 = (3 + 1)/(3 − 1)`, and at `Rb = 5` it is `5/2 > 2`.
4. **Known answer for the radiotracer form**: `Sb = 50/2 = 25` and `mx = 1 · (100/25 − 1) = 3`.
-/

namespace Coelestis.Analytical.Test

open Coelestis.Analytical Real

/-- Test 1a / 2: blend of one unit of sample (`Rx = 1`) and one of spike (`Rs = 9`). -/
example : blendRatio 1 (1 / 2) 1 9 (1 / 2) 1 = 5 := by norm_num [blendRatio]

/-- Test 2: the dilution equation returns the sample amount `1` from `Rb = 5`. -/
example : isotopeDilutionAmount 1 9 (1 / 2) (1 / 2) 1 5 = 1 := by
  norm_num [isotopeDilutionAmount]

/-- Test 2 via the theorem, with unequal abundances: `θx = 1/4`, `Nx = 2` gives blend ratio
`(1·(1/2) + 9·(1/2))/(1/2 + 1/2) = 5`, and the equation recovers `Nx = 2`. -/
example : (2 : ℝ) = isotopeDilutionAmount 1 9 (1 / 4) (1 / 2) 1 5 := by
  have h := (isotope_dilution_equation 1 (1 / 4) 2 9 (1 / 2) 1 (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num)).2
  have hb : blendRatio 1 (1 / 4) 2 9 (1 / 2) 1 = 5 := by norm_num [blendRatio]
  rwa [hb] at h

/-- Test 1a: the blend ratio of the witness lies strictly between `1` and `9`. -/
example : blendRatio 1 (1 / 2) 1 9 (1 / 2) 1 ∈ Set.Ioo (1 : ℝ) 9 :=
  blendRatio_mem_Ioo 1 (1 / 2) 1 9 (1 / 2) 1 (by norm_num) (by norm_num) one_pos one_pos
    (by norm_num)

/-- Test 3: error magnification `2` at the geometric mean `3`, and `5/2` at `Rb = 5`. -/
example : errorMagnification 1 9 3 = 2 ∧ errorMagnification 1 9 5 = 5 / 2 := by
  constructor <;> norm_num [errorMagnification, abs_of_pos]

/-- Test 3 via the theorems: `√(1 · 9) = 3`, so the minimum value is `(3 + 1)/(3 − 1) = 2`. -/
example : errorMagnification 1 9 (√(1 * 9)) = 2 := by
  rw [errorMagnification_geomMean 1 9 one_pos (by norm_num)]
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9, Real.sqrt_one]; norm_num

/-- Test 3: the minimum is not attained at `Rb = 5 ≠ 3`. -/
example : errorMagnification 1 9 (√(1 * 9)) < errorMagnification 1 9 5 := by
  have h := errorMagnification_ge_geomMean 1 9 5 one_pos (by norm_num) (by norm_num)
  have h9 : √((1 : ℝ) * 9) = 3 := by
    rw [one_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine lt_of_le_of_ne h.1 fun he => ?_
  have := h.2.mp he.symm
  rw [h9] at this; norm_num at this

/-- Test 1b / 4: radiotracer witness; the theorem recovers `mx = 3`. -/
example : (3 : ℝ) = 1 * (100 / (50 / 2) - 1) :=
  specific_activity_dilution 3 1 100 100 2 50 (by norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Test 4: the same numbers computed by hand. -/
example : (1 : ℝ) * (100 / (50 / 2) - 1) = 3 := by norm_num

end Coelestis.Analytical.Test
