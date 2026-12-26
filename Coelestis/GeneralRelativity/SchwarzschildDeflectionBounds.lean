import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Two-sided bound for the exact Schwarzschild light deflection integral (GR-03)

GR-46 differentiates the zero of a truncated orbit. Here the full deflection integral is bounded.
Let `r₀` be the closest approach and `ε = GM/(c² r₀)`. The first integral of the null orbit is
`(du/dφ)² = (1 - 2ε) u₀² - u² + 2 M u³`. With `u = u₀ sin χ` it factors as
`u₀² cos² χ (1 - 2 ε g(χ))`, `g = sin χ + 1/(1 + sin χ)`, so the total deflection is
`α(ε) = 2 ∫₀^{π/2} ((1 - 2 ε g)^{-1/2} - 1) dχ`. For `0 ≤ ε ≤ 1/6`,
`4 ε ≤ α(ε) ≤ 4 ε + 18 ε²`.

Setting: the integral is the definition; the reduction from the geodesic is explained above and is
not formalized. Proof sketch: `1 ≤ g ≤ 3/2`, `∫ g = 2`, and
`1 + y ≤ (1 - 2y)^{-1/2} ≤ 1 + y + 3y²` for `0 ≤ y ≤ 1/4`.
Catalogue id: GR-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Real Set
open scoped Interval

namespace Coelestis.GeneralRelativity

/-- The angular factor `g(χ) = sin χ + 1/(1 + sin χ)` of the null orbit integral. -/
noncomputable def deflectionProfile (χ : ℝ) : ℝ := sin χ + 1 / (1 + sin χ)

/-- Total deflection of a null Schwarzschild orbit with `ε = GM/(c² r₀)`. -/
noncomputable def schwarzschildDeflection (ε : ℝ) : ℝ :=
  2 * ∫ χ in (0 : ℝ)..π / 2, (1 / √(1 - 2 * (ε * deflectionProfile χ)) - 1)

private theorem inv_sqrt_bounds {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    1 + y ≤ 1 / √(1 - 2 * y) ∧ 1 / √(1 - 2 * y) ≤ 1 + y + 3 * y ^ 2 := by
  have hPos : 0 < 1 - 2 * y := by linarith
  have hRoot : 0 < √(1 - 2 * y) := Real.sqrt_pos.mpr hPos
  have hSq : √(1 - 2 * y) ^ 2 = 1 - 2 * y := Real.sq_sqrt hPos.le
  constructor
  · rw [le_div_iff₀ hRoot]
    by_contra! hLarge
    have hSquare : 1 < ((1 + y) * √(1 - 2 * y)) ^ 2 := by nlinarith
    rw [mul_pow, hSq] at hSquare
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3]
  · rw [div_le_iff₀ hRoot]
    by_contra! hSmall
    have hNonneg : 0 ≤ (1 + y + 3 * y ^ 2) * √(1 - 2 * y) := by positivity
    have hSquare : ((1 + y + 3 * y ^ 2) * √(1 - 2 * y)) ^ 2 < 1 := by nlinarith
    rw [mul_pow, hSq] at hSquare
    have hExpand : (1 + y + 3 * y ^ 2) ^ 2 * (1 - 2 * y) =
        1 + y ^ 2 * (3 - 8 * y - 3 * y ^ 2 - 18 * y ^ 3) := by ring
    have hCube : y ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hy hy' 3
    have hSquareBound : y ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hy hy' 2
    have hBracket : 0 ≤ 3 - 8 * y - 3 * y ^ 2 - 18 * y ^ 3 := by
      norm_num at hCube hSquareBound
      linarith
    have hProduct := mul_nonneg (sq_nonneg y) hBracket
    rw [hExpand] at hSquare
    linarith

private theorem sin_mem {χ : ℝ} (hχ : χ ∈ Icc 0 (π / 2)) : 0 ≤ sin χ ∧ sin χ ≤ 1 :=
  ⟨sin_nonneg_of_nonneg_of_le_pi hχ.1 (by linarith [hχ.2, pi_pos]), sin_le_one χ⟩

private theorem profile_bounds {χ : ℝ} (hχ : χ ∈ Icc 0 (π / 2)) :
    1 ≤ deflectionProfile χ ∧ deflectionProfile χ ≤ 3 / 2 := by
  obtain ⟨hLow, hHigh⟩ := sin_mem hχ
  have hDenom : 0 < 1 + sin χ := by linarith
  have hEq : deflectionProfile χ = (1 + sin χ + sin χ ^ 2) / (1 + sin χ) := by
    unfold deflectionProfile
    field_simp
    ring
  rw [hEq]
  constructor
  · rw [le_div_iff₀ hDenom]
    nlinarith
  · rw [div_le_iff₀ hDenom]
    nlinarith

private theorem profile_continuousOn : ContinuousOn deflectionProfile (Icc 0 (π / 2)) := by
  apply continuous_sin.continuousOn.add
  apply continuousOn_const.div (continuous_const.add continuous_sin).continuousOn
  intro χ hχ
  have := (sin_mem hχ).1
  positivity

/-- The profile integrates to two, which gives Einstein's coefficient four. -/
theorem integral_deflectionProfile : ∫ χ in (0 : ℝ)..π / 2, deflectionProfile χ = 2 := by
  have hOrder : (0 : ℝ) ≤ π / 2 := by positivity
  have hDeriv (χ : ℝ) (hχ : χ ∈ uIcc 0 (π / 2)) :
      HasDerivAt (fun x => -cos x - cos x / (1 + sin x)) (deflectionProfile χ) χ := by
    rw [uIcc_of_le hOrder] at hχ
    have hDenom : 1 + sin χ ≠ 0 := by linarith [(sin_mem hχ).1]
    have h := (hasDerivAt_cos χ).fun_neg.fun_sub
      ((hasDerivAt_cos χ).fun_div ((hasDerivAt_sin χ).const_add 1) hDenom)
    refine h.congr_deriv ?_
    have hQuotient : (-sin χ * (1 + sin χ) - cos χ * cos χ) / (1 + sin χ) ^ 2 =
        -(1 / (1 + sin χ)) := by
      have hTrig : -sin χ * (1 + sin χ) - cos χ * cos χ = -(1 + sin χ) := by
        linear_combination -(sin_sq_add_cos_sq χ)
      rw [hTrig]
      field_simp
    rw [hQuotient]
    unfold deflectionProfile
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hOrder]; exact profile_continuousOn))]
  norm_num

/-- Einstein's value `4 ε` with an explicit second-order error for the exact deflection. -/
theorem schwarzschildDeflection_bounds {ε : ℝ} (hWeak : ε ∈ Icc (0 : ℝ) (1 / 6)) :
    4 * ε ≤ schwarzschildDeflection ε ∧ schwarzschildDeflection ε ≤ 4 * ε + 18 * ε ^ 2 := by
  have hOrder : (0 : ℝ) ≤ π / 2 := by positivity
  have hSmall (χ : ℝ) (hχ : χ ∈ Icc 0 (π / 2)) :
      0 ≤ ε * deflectionProfile χ ∧ ε * deflectionProfile χ ≤ 1 / 4 := by
    obtain ⟨hLow, hHigh⟩ := profile_bounds hχ
    constructor
    · exact mul_nonneg hWeak.1 (by linarith)
    · nlinarith [hWeak.1, hWeak.2]
  have hProfile : IntervalIntegrable deflectionProfile MeasureTheory.volume 0 (π / 2) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hOrder]; exact profile_continuousOn)
  have hIntegrand : IntervalIntegrable
      (fun χ => 1 / √(1 - 2 * (ε * deflectionProfile χ)) - 1)
      MeasureTheory.volume 0 (π / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hOrder]
    apply ContinuousOn.sub _ continuousOn_const
    apply continuousOn_const.div
    · exact (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_const.mul profile_continuousOn))).sqrt
    · intro χ hχ
      have h := (hSmall χ hχ).2
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hLower : ∫ χ in (0 : ℝ)..π / 2, ε * deflectionProfile χ ≤
      ∫ χ in (0 : ℝ)..π / 2, (1 / √(1 - 2 * (ε * deflectionProfile χ)) - 1) := by
    apply intervalIntegral.integral_mono_on hOrder (hProfile.const_mul ε) hIntegrand
    intro χ hχ
    obtain ⟨h0, h1⟩ := hSmall χ hχ
    linarith [(inv_sqrt_bounds h0 h1).1]
  have hUpper : ∫ χ in (0 : ℝ)..π / 2, (1 / √(1 - 2 * (ε * deflectionProfile χ)) - 1) ≤
      ∫ χ in (0 : ℝ)..π / 2, (ε + 9 / 2 * ε ^ 2) * deflectionProfile χ := by
    apply intervalIntegral.integral_mono_on hOrder hIntegrand (hProfile.const_mul _)
    intro χ hχ
    obtain ⟨h0, h1⟩ := hSmall χ hχ
    obtain ⟨hLow, hHigh⟩ := profile_bounds hχ
    have hSquare : deflectionProfile χ ^ 2 ≤ 3 / 2 * deflectionProfile χ := by nlinarith
    have hScaled := mul_le_mul_of_nonneg_left hSquare (sq_nonneg ε)
    have hBound := (inv_sqrt_bounds h0 h1).2
    nlinarith
  rw [intervalIntegral.integral_const_mul, integral_deflectionProfile] at hLower hUpper
  unfold schwarzschildDeflection
  constructor <;> linarith

end Coelestis.GeneralRelativity
