import Coelestis.Organic.ZeroPointIsotopeEffect

/-!
# Tests for the zero-point-energy kinetic isotope effect

1. **Known answer, frequencies**: `k = 4`, `μ_H = 1` give `ω_H = 2`; `μ_D = 4` gives `ω_D = 1`
   (the ratio `√(μ_D/μ_H) = 2`).
2. **Known answer, zero-point energy and rate**: with `ħ = 2`, `ZPE_H = 2`; with `A = 1`,
   `E_b = 1`, `k_B T = 1` the rate is `exp(−(1 − 2)) = e`.
3. **The hypotheses hold together**: `A = k_B = T = 1`, `ħ = 2`, `k = 4`, `μ_H = 1 < μ_D = 4`
   satisfy `one_lt_zpeRate_ratio`, and `zpeRate_ratio` gives the ratio `e`.
-/

set_option autoImplicit false

namespace Coelestis.Organic.Test

open Coelestis.Organic

private lemma omegaH : stretchFrequency 4 1 = 2 := by
  rw [stretchFrequency, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma omegaD : stretchFrequency 4 4 = 1 := by
  rw [stretchFrequency, show (4 : ℝ) / 4 = 1 by norm_num, Real.sqrt_one]

/-- Test 2: `ZPE = ħ ω / 2 = 2` for `ħ = 2`, `ω = 2`. -/
example : zeroPointEnergy 2 (stretchFrequency 4 1) = 2 := by
  rw [omegaH]; norm_num [zeroPointEnergy]

/-- Test 2 (continued): the rate with `A = 1`, `E_b = 1`, `ħ = 2`, `k_B T = 1` is `e`. -/
example : zpeRate 1 1 2 1 1 4 1 = Real.exp 1 := by
  rw [zpeRate, omegaH]; norm_num [zeroPointEnergy]

/-- Test 2 (continued): the deuterium rate in the same setting is `exp 0 = 1`, so the ratio is
`e = exp(ZPE_H − ZPE_D)`. -/
example : zpeRate 1 1 2 1 1 4 4 = 1 := by
  rw [zpeRate, omegaD]; norm_num [zeroPointEnergy]

/-- Test 3: the hypotheses of `one_lt_zpeRate_ratio` hold together; hydrogen reacts faster. -/
example : 1 < zpeRate 1 1 2 1 1 4 1 / zpeRate 1 1 2 1 1 4 4 :=
  one_lt_zpeRate_ratio one_pos (by norm_num) one_pos one_pos (by norm_num) one_pos (by norm_num)

/-- Test 3 (continued): through `zpeRate_ratio` the ratio is `exp((ZPE_H − ZPE_D)/(k_B T)) = e`,
matching the two rates computed above. -/
example : zpeRate 1 1 2 1 1 4 1 / zpeRate 1 1 2 1 1 4 4 = Real.exp 1 := by
  rw [zpeRate_ratio one_pos one_pos one_pos, omegaH, omegaD]
  norm_num [zeroPointEnergy]

end Coelestis.Organic.Test
