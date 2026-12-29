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
Catalogue id: GR-03. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory

open scoped Interval

namespace Coelestis.GeneralRelativity

/-- The angular factor `g(χ) = sin χ + 1/(1 + sin χ)` of the null orbit integral. -/
noncomputable def deflectionProfile (χ : ℝ) : ℝ := sin χ + 1 / (1 + sin χ)

/-- Total deflection of a null Schwarzschild orbit with `ε = GM/(c² r₀)`. -/
noncomputable def schwarzschildDeflection (ε : ℝ) : ℝ :=
  2 * ∫ χ in (0 : ℝ)..π / 2, (1 / √(1 - 2 * (ε * deflectionProfile χ)) - 1)

/-- The profile integrates to two, which gives Einstein's coefficient four. -/
theorem integral_deflectionProfile : ∫ χ in (0 : ℝ)..π / 2, deflectionProfile χ = 2 := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  let F (t : ℝ) := -cos t - cos t / (1 + sin t)
  have hDeriv (t : ℝ) (ht : t ∈ uIcc 0 (π / 2)) :
      HasDerivAt F (deflectionProfile t) t := by
    rw [uIcc_of_le hπ] at ht
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    have hDen : 0 < 1 + sin t := by linarith
    have hS : HasDerivAt (fun x => 1 + sin x) (cos t) t := by
      exact ((hasDerivAt_sin t).const_add (1 : ℝ))
    have hC := hasDerivAt_cos t
    convert hC.neg.sub (hC.div hS hDen.ne') using 1
    unfold deflectionProfile
    field_simp [hDen.ne']
    nlinarith [sin_sq_add_cos_sq t]
  have hIntegral : IntervalIntegrable deflectionProfile volume 0 (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hπ]
    unfold deflectionProfile
    apply continuous_sin.continuousOn.add
    apply continuousOn_const.div (continuous_const.add continuous_sin).continuousOn
    intro t ht
    change 1 + sin t ≠ 0
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hIntegral]
  norm_num [F]

/-- Einstein's value `4 ε` with an explicit second-order error for the exact deflection. -/
theorem schwarzschildDeflection_bounds {ε : ℝ} (hWeak : ε ∈ Icc (0 : ℝ) (1 / 6)) :
    4 * ε ≤ schwarzschildDeflection ε ∧ schwarzschildDeflection ε ≤ 4 * ε + 18 * ε ^ 2 := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hProfile (t : ℝ) (ht : t ∈ Icc 0 (π / 2)) : 1 ≤ deflectionProfile t ∧ deflectionProfile t ≤ 3 / 2 := by
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    have hDen : 0 < 1 + sin t := by linarith
    have hId : deflectionProfile t = (sin t ^ 2 + sin t + 1) / (1 + sin t) := by
      unfold deflectionProfile
      field_simp [hDen.ne'] <;> ring
    rw [hId]
    constructor
    · rw [le_div_iff₀ hDen]
      nlinarith [sq_nonneg (sin t)]
    · rw [div_le_iff₀ hDen]
      nlinarith [mul_nonneg (sub_nonneg.mpr (sin_le_one t)) (show 0 ≤ sin t + 1 / 2 by linarith)]
  have hScalar (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
      y ≤ 1 / √(1 - 2 * y) - 1 ∧ 1 / √(1 - 2 * y) - 1 ≤ y + 3 * y ^ 2 := by
    let s := √(1 - 2 * y)
    have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hSq : s ^ 2 = 1 - 2 * y := Real.sq_sqrt (by linarith)
    have hLowSq : ((1 + y) * s) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [mul_pow, hSq]
      nlinarith [mul_nonneg (sq_nonneg y) hy]
    have hLow := (sq_le_sq₀ (by positivity) (by norm_num)).mp hLowSq
    have hY2 : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by gcongr
    have hY3 : y ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by gcongr
    have hB : 0 ≤ 3 - 8 * y - 3 * y ^ 2 - 18 * y ^ 3 := by linarith
    have hHighSq : (1 : ℝ) ^ 2 ≤ ((1 + y + 3 * y ^ 2) * s) ^ 2 := by
      rw [mul_pow, hSq]
      nlinarith only [mul_nonneg (sq_nonneg y) hB]
    have hHigh := (sq_le_sq₀ (by norm_num) (by positivity)).mp hHighSq
    change y ≤ 1 / s - 1 ∧ 1 / s - 1 ≤ y + 3 * y ^ 2
    constructor
    · have h := (le_div_iff₀ hs).mpr hLow
      linarith
    · have h := (div_le_iff₀ hs).mpr hHigh
      linarith
  let f (t : ℝ) := 1 / √(1 - 2 * (ε * deflectionProfile t)) - 1
  let l (t : ℝ) := ε * deflectionProfile t
  let u (t : ℝ) := (ε + 9 / 2 * ε ^ 2) * deflectionProfile t
  have hProfileCont : ContinuousOn deflectionProfile (Icc 0 (π / 2)) := by
    unfold deflectionProfile
    apply continuous_sin.continuousOn.add
    apply continuousOn_const.div (continuous_const.add continuous_sin).continuousOn
    intro t ht
    change 1 + sin t ≠ 0
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    linarith
  have hY (t : ℝ) (ht : t ∈ Icc 0 (π / 2)) :
      0 ≤ ε * deflectionProfile t ∧ ε * deflectionProfile t ≤ 1 / 4 := by
    have hg := hProfile t ht
    exact ⟨mul_nonneg hWeak.1 (by linarith), by
      have h := mul_le_mul hWeak.2 hg.2 (show 0 ≤ deflectionProfile t by linarith) (by norm_num)
      linarith⟩
  have hFCont : ContinuousOn f (Icc 0 (π / 2)) := by
    unfold f
    refine (continuousOn_const.div ?_ ?_).sub continuousOn_const
    · exact continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul hProfileCont)))
    · intro t ht
      exact (Real.sqrt_pos.mpr (by linarith [(hY t ht).2])).ne'
  have hFInt : IntervalIntegrable f volume 0 (π / 2) :=
    hFCont.intervalIntegrable_of_Icc hπ
  have hLInt : IntervalIntegrable l volume 0 (π / 2) :=
    (continuousOn_const.mul hProfileCont).intervalIntegrable_of_Icc hπ
  have hUInt : IntervalIntegrable u volume 0 (π / 2) :=
    (continuousOn_const.mul hProfileCont).intervalIntegrable_of_Icc hπ
  have hLower := intervalIntegral.integral_mono_on hπ hLInt hFInt
    (fun t ht => (hScalar _ (hY t ht).1 (hY t ht).2).1)
  have hUpper := intervalIntegral.integral_mono_on hπ hFInt hUInt (fun t ht => by
    have hg := hProfile t ht
    have h := (hScalar _ (hY t ht).1 (hY t ht).2).2
    have hg2 : deflectionProfile t ^ 2 ≤ 3 / 2 * deflectionProfile t := by
      nlinarith [mul_le_mul_of_nonneg_right hg.2 (show 0 ≤ deflectionProfile t by linarith)]
    have hTail := mul_le_mul_of_nonneg_left hg2 (sq_nonneg ε)
    change 1 / √(1 - 2 * (ε * deflectionProfile t)) - 1 ≤ _
    unfold u
    nlinarith only [h, hTail])
  unfold l at hLower
  unfold u at hUpper
  rw [intervalIntegral.integral_const_mul, integral_deflectionProfile] at hLower hUpper
  change 4 * ε ≤ 2 * (∫ t in (0 : ℝ)..π / 2, f t) ∧
    2 * (∫ t in (0 : ℝ)..π / 2, f t) ≤ 4 * ε + 18 * ε ^ 2
  constructor <;> linarith

end Coelestis.GeneralRelativity
