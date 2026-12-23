import Coelestis.SoftMatter.DebyeFormFactor

/-!
# Tests for the Debye scattering function of the ideal Gaussian chain

1. **The hypotheses can hold together.** The only hypothesis is `0 < x` with `x = q² N b²/6`.
   At `q = 1`, `b = 1`, `N = 6` this gives `x = 1 > 0`, and the discrete variable
   `y = x/N = 1/6` agrees with `q² b²/6`.
2. **Known answers** of the definitions:
   * one bead (`N = 0`) scatters with `P_0(y) = 1`;
   * at `q = 0` every chain has `P_N(0) = 1`;
   * a dumbbell (`N = 1`) has `P_1(y) = (1 + e^{−y})/2`. Differentiating this explicit form gives
     slope `−1/2` at `y = 0`, the value `−N (N + 2)/(3 (N + 1))` at `N = 1` claimed by the
     discrete Guinier law;
   * `g_D(1) = 2/e` and `g_D(2) = (1 + e^{−2})/2`.
-/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

/-- Non-vacuity: `q = 1`, `b = 1`, `N = 6` give `x = q² N b²/6 = 1 > 0`, and `x/N = q² b²/6`. -/
example :
    let q : ℝ := 1
    let b : ℝ := 1
    let N : ℕ := 6
    0 < q ^ 2 * N * b ^ 2 / 6 ∧ (q ^ 2 * N * b ^ 2 / 6) / N = q ^ 2 * b ^ 2 / 6 := by
  norm_num

/-- A single bead scatters with form factor `1` at every `q`. -/
example (y : ℝ) : gaussianChainFormFactor 0 y = 1 := by
  simp [gaussianChainFormFactor]

/-- At `q = 0` (`y = 0`) the form factor is `1` for every chain length. -/
example (N : ℕ) : gaussianChainFormFactor N 0 = 1 := by
  have hPos : ((N : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  simp only [gaussianChainFormFactor, neg_zero, zero_mul, Real.exp_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- Dumbbell form factor `P_1(y) = (1 + e^{−y})/2`. -/
private theorem dumbbell_formFactor (y : ℝ) :
    gaussianChainFormFactor 1 y = (1 + Real.exp (-y)) / 2 := by
  simp only [gaussianChainFormFactor, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Independent slope of the dumbbell form factor at `y = 0`, matching
`−N (N + 2)/(3 (N + 1)) = −1/2` at `N = 1`. -/
example : HasDerivAt (gaussianChainFormFactor 1)
    (-(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2)) / (3 * (((1 : ℕ) : ℝ) + 1))) 0 := by
  have hFun : gaussianChainFormFactor 1 = fun y : ℝ => (1 + Real.exp (-y)) / 2 :=
    funext dumbbell_formFactor
  rw [hFun]
  have hExp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-0) * (-1)) 0 :=
    (Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)
  have hSum := (hExp.const_add 1).div_const 2
  convert hSum using 1
  norm_num

/-- Known value `g_D(1) = 2/e`. -/
example : debyeFunction 1 = 2 * Real.exp (-1) := by
  simp [debyeFunction]

/-- Known value `g_D(2) = (1 + e^{−2})/2`. -/
example : debyeFunction 2 = (1 + Real.exp (-2)) / 2 := by
  simp only [debyeFunction]
  ring

/-- The continuum integral at `x = 1` evaluates, through `debyeFunction_eq_integral`, to the
known value `2/e`. -/
example : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Real.exp (-1 * |s - t|)) = 2 * Real.exp (-1) := by
  rw [debyeFunction_eq_integral 1 one_pos]
  simp [debyeFunction]

/-- The discrete chains at `x = 1` converge to `g_D(1) = 2/e`. -/
example : Filter.Tendsto (fun N : ℕ => gaussianChainFormFactor N (1 / N)) Filter.atTop
    (nhds (2 * Real.exp (-1))) := by
  have h := gaussianChainFormFactor_tendsto_debye 1 one_pos
  simpa [debyeFunction] using h

/-- The discrete Guinier slope at `N = 2`: `−2·4/(3·3) = −8/9`. -/
example : HasDerivAt (gaussianChainFormFactor 2) (-8 / 9) 0 := by
  have h := hasDerivAt_gaussianChainFormFactor_zero 2
  convert h using 1
  norm_num

end CoelestisTest.SoftMatter
