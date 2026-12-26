import Coelestis.Environmental.BandSaturationLogForcing

/-!
# The doubling increment of band absorption is always below its saturated value (EG-08)

Theory. Absorption by a band whose coefficient falls off exponentially from the line centre,
`k(ν) = k₀ exp (-|ν - ν₀|/ℓ)`. For large amounts the increment under doubling tends to
`2 ℓ log 2` (`bandAbsorption_doubling_tendsto`).

Assumptions. `k₀, ℓ, C > 0`.

Main result. For every finite `C` the increment is strictly smaller than `2 ℓ log 2`, and the
shortfall is at most `2 ℓ e^(-C k₀) log 2`. So "every doubling adds the same amount" is false at
each finite amount, not only in the optically thin limit, while the error decays exponentially.

Proof sketch. Subtracting two instances of `bandAbsorption_eq_integral`, the increment is
`2 ℓ ∫_a^{2a} (1 - e^(-u))/u du` with `a = C k₀`. The shortfall is `2 ℓ ∫_a^{2a} e^(-u)/u du`, a
positive integral bounded by `e^(-a) ∫_a^{2a} du/u`.

Not covered: other line shapes, overlap of bands, the conversion to radiative forcing.

Catalogue id: EG-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

open MeasureTheory Set

private lemma saturationIntegrand_bound {u : ℝ} (hu : 0 < u) :
    ‖(1 - Real.exp (-u)) / u‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - Real.exp (-u) := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    linarith
  have h2 : 1 - Real.exp (-u) ≤ u := by
    have := Real.add_one_le_exp (-u)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1 hu.le), div_le_one hu]
  exact h2

private lemma saturationIntegrand_intervalIntegrable {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun u : ℝ => (1 - Real.exp (-u)) / u) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
  exact Measure.integrableOn_of_bounded (M := 1) (by simp)
    (by fun_prop : Measurable fun u : ℝ => (1 - Real.exp (-u)) / u).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => saturationIntegrand_bound hu.1)

private lemma expDiv_continuousOn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Icc a b) := by
  have hNum : Continuous (fun u : ℝ => Real.exp (-u)) := by fun_prop
  exact hNum.continuousOn.div continuousOn_id fun u hu => (ha.trans_le hu.1).ne'

/-- The doubling increment is the saturated value minus an explicit positive integral. -/
theorem bandAbsorption_doubling_eq (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hC : 0 < C) :
    bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C =
      2 * ℓ * (Real.log 2 - ∫ u in (C * k₀)..(2 * (C * k₀)), Real.exp (-u) / u) := by
  have ha : 0 < C * k₀ := mul_pos hC hk₀
  have hab : C * k₀ ≤ 2 * (C * k₀) := by linarith
  have h2a : 0 < 2 * (C * k₀) := by linarith
  rw [bandAbsorption_eq_integral k₀ ℓ ν₀ (2 * C) hk₀ hℓ (by linarith),
    bandAbsorption_eq_integral k₀ ℓ ν₀ C hk₀ hℓ hC, mul_assoc 2 C k₀, ← mul_sub,
    intervalIntegral.integral_interval_sub_left (saturationIntegrand_intervalIntegrable h2a)
      (saturationIntegrand_intervalIntegrable ha)]
  congr 1
  have hInv : IntervalIntegrable (fun u : ℝ => 1 / u) volume (C * k₀) (2 * (C * k₀)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id fun u hu => (ha.trans_le hu.1).ne'
  have hExp : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume
      (C * k₀) (2 * (C * k₀)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact expDiv_continuousOn ha
  have hSplit : (fun u : ℝ => (1 - Real.exp (-u)) / u) =
      fun u => 1 / u - Real.exp (-u) / u := by
    funext u
    ring
  have hRatio : 2 * (C * k₀) / (C * k₀) = 2 := by field_simp
  rw [hSplit, intervalIntegral.integral_sub hInv hExp, integral_one_div_of_pos ha h2a, hRatio]

/-- **No finite amount is fully saturated.** The doubling increment is strictly below
`2 ℓ log 2`, with an exponentially small shortfall. -/
theorem bandAbsorption_doubling_shortfall (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ)
    (hC : 0 < C) :
    bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C < 2 * ℓ * Real.log 2 ∧
      2 * ℓ * Real.log 2 - (bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C) ≤
        2 * ℓ * (Real.exp (-(C * k₀)) * Real.log 2) := by
  have ha : 0 < C * k₀ := mul_pos hC hk₀
  have hlt : C * k₀ < 2 * (C * k₀) := by linarith
  have h2a : 0 < 2 * (C * k₀) := by linarith
  have hContExp := expDiv_continuousOn (b := 2 * (C * k₀)) ha
  have hContInv : ContinuousOn (fun u : ℝ => Real.exp (-(C * k₀)) * (1 / u))
      (Icc (C * k₀) (2 * (C * k₀))) :=
    continuousOn_const.mul
      (continuousOn_const.div continuousOn_id fun u hu => (ha.trans_le hu.1).ne')
  have hPos : 0 < ∫ u in (C * k₀)..(2 * (C * k₀)), Real.exp (-u) / u := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hlt (continuousOn_const (c := (0 : ℝ))) hContExp
      (fun u hu => (div_pos (Real.exp_pos _) (ha.trans hu.1)).le)
      ⟨C * k₀, left_mem_Icc.mpr hlt.le, div_pos (Real.exp_pos _) ha⟩
    simpa using h
  have hUpper : ∫ u in (C * k₀)..(2 * (C * k₀)), Real.exp (-u) / u ≤
      Real.exp (-(C * k₀)) * Real.log 2 := by
    have hIntExp : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume
        (C * k₀) (2 * (C * k₀)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hlt.le]
      exact hContExp
    have hIntInv : IntervalIntegrable (fun u : ℝ => Real.exp (-(C * k₀)) * (1 / u)) volume
        (C * k₀) (2 * (C * k₀)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hlt.le]
      exact hContInv
    have hMono := intervalIntegral.integral_mono_on hlt.le hIntExp hIntInv
      (fun u hu => by
        have huPos : 0 < u := ha.trans_le hu.1
        have hE : Real.exp (-u) ≤ Real.exp (-(C * k₀)) :=
          Real.exp_le_exp.mpr (by linarith [hu.1])
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hE huPos.le)
    have hRatio : 2 * (C * k₀) / (C * k₀) = 2 := by field_simp
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha h2a, hRatio] at hMono
    exact hMono
  rw [bandAbsorption_doubling_eq k₀ ℓ ν₀ C hk₀ hℓ hC]
  have h2ℓ : 0 < 2 * ℓ := by linarith
  constructor
  · nlinarith [mul_pos h2ℓ hPos]
  · nlinarith [mul_le_mul_of_nonneg_left hUpper h2ℓ.le]

end Coelestis.Environmental
