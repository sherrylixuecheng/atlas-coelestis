import Coelestis.RateTheory.InstantonBounceAction
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Existence of the instanton bounce and its action (RT-13)

Theory. For a one-dimensional barrier `V` with two simple turning points `a < b` at energy `E`
(`V(a) = V(b) = E`, `V > E` on `(a, b)`, `V'(a) > 0 > V'(b)`), the Euclidean equation of
motion `m q̈ = V'(q)` (motion in the inverted potential) has a *bounce*: a solution on a finite
imaginary-time interval `[0, 2T]` that leaves `a` at rest, reaches `b` at `τ = T` and returns
to `a`. Its Euclidean action measured from `E` equals the WKB barrier integral
`2 ∫_a^b √(2m(V − E))`.

Setting and assumptions (explicit hypotheses): `m > 0`; `V` differentiable with continuous
derivative (`C¹`); the turning-point and barrier conditions above.

Construction (all derived): a quadratic lower bound `V − E ≥ k (x − a)(b − x)` from the simple
turning points; integrability of the inverse speed `1/√(2(V − E)/m)` on `[a, b]`, so the
half-period `T = ∫_a^b dx / √(2(V − E)/m)` is finite; the time function
`τ(x) = ∫_a^x dx'/√(2(V − E)/m)` is continuous and strictly increasing, and its inverse `q` is
continuous with `q̇ = √(2(V(q) − E)/m)`; then `q̈ = V'(q)/m` in the interior; one-sided
derivatives at the turning point `b` (from the limits of the derivatives) allow the path to be
reflected, `q(τ) = q(2T − τ)` for `τ ≥ T`, giving a solution through `τ = T`.

Main results:
* `bounce_action_eq_twice_wkb_of_interior`: the action identity for any path that solves the
  equation of motion in the open interval and is continuous (with its velocity) up to the ends;
* `exists_bounce`: existence of the bounce (`IsBounce`);
* `bounce_action_of_isBounce` and `exists_bounce_action_eq_twice_wkb`: the bounce exists and
  its Euclidean action is `2 ∫_a^b √(2m(V − E))`, with no path among the hypotheses.

Version: one dimension, finite-time bounce at energy `E` between simple turning points;
the equation of motion holds on the open interval `(0, 2T)` (including the far turning
point `τ = T`), the endpoints are reached continuously.

Not covered here: uniqueness of the bounce (proved in `InstantonContinuumLink`); the zero-energy limit `E → V_min` (infinite period);
fluctuation factors (see `InstantonRateLaplace`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Coelestis.RateTheory

/-- **Bounce action = WKB integral, interior version.** As `bounce_action_eq_twice_wkb`, but the
equation of motion is required only on the open interval `(τ₀, τ₂)`, with `q` and `q'`
continuous on the closed interval. -/
theorem bounce_action_eq_twice_wkb_of_interior (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ)
    (τ₀ τ₁ τ₂ : ℝ) (hm : 0 < m) (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqCont : ContinuousOn q (Icc τ₀ τ₂)) (hq'Cont : ContinuousOn q' (Icc τ₀ τ₂))
    (hqDeriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Ioo τ₀ τ₂, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E)
    (hReach : q τ₁ = b) (hReturn : q τ₂ = a)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    euclideanActionFrom m E V q τ₀ τ₂ = 2 * wkbBarrierIntegral m E V a b := by
  have hOrder₀₂ : τ₀ ≤ τ₂ := hOrder₀₁.trans hOrder₁₂
  have hVCont : Continuous V :=
    continuous_iff_continuousAt.2 fun x => (hVDeriv x).continuousAt
  -- Energy conservation from the equation of motion.
  set F : ℝ → ℝ := fun τ => m / 2 * (q' τ * q' τ) - V (q τ) with hF
  have hFCont : ContinuousOn F (Icc τ₀ τ₂) := by
    simp only [hF]
    exact (continuousOn_const.mul (hq'Cont.mul hq'Cont)).sub (hVCont.comp_continuousOn hqCont)
  have hFDeriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt F 0 τ := by
    intro τ hτ
    have hKin := ((hq'Deriv τ hτ).mul (hq'Deriv τ hτ)).const_mul (m / 2)
    have hPot := (hVDeriv (q τ)).comp τ (hqDeriv τ hτ)
    refine (hKin.sub hPot).congr_deriv ?_
    linear_combination (q' τ) * hEOM τ hτ
  have hEn : ∀ τ ∈ Icc τ₀ τ₂, m / 2 * q' τ ^ 2 = V (q τ) - E := by
    intro τ hτ
    have hConst : F τ = F τ₀ := by
      rcases eq_or_lt_of_le hτ.1 with hEq | hLt
      · rw [hEq]
      · obtain ⟨c, _, hSlope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hLt
          (hFCont.mono (Icc_subset_Icc le_rfl hτ.2))
          (fun x hx => hFDeriv x ⟨hx.1, hx.2.trans_le hτ.2⟩)
        have h0 : (F τ - F τ₀) / (τ - τ₀) = 0 := hSlope.symm
        rcases div_eq_zero_iff.1 h0 with h | h
        · linarith
        · exact absurd h (sub_ne_zero.2 hLt.ne')
    simp only [hF, hRest, hStart, hTurn] at hConst
    linear_combination hConst
  set p : ℝ → ℝ := fun x => Real.sqrt (2 * m * (V x - E)) with hp
  have hpCont : Continuous p := by
    simp only [hp]
    fun_prop
  have hpq : ∀ τ ∈ Icc τ₀ τ₂, p (q τ) = |m * q' τ| := by
    intro τ hτ
    have hKey : 2 * m * (V (q τ) - E) = (m * q' τ) ^ 2 := by
      rw [← hEn τ hτ]; ring
    simp only [hp, hKey, Real.sqrt_sq_eq_abs]
  have hIcc₀₁ : Icc τ₀ τ₁ ⊆ Icc τ₀ τ₂ := Icc_subset_Icc_right hOrder₁₂
  have hIcc₁₂ : Icc τ₁ τ₂ ⊆ Icc τ₀ τ₂ := Icc_subset_Icc_left hOrder₀₁
  -- Step 1: almost everywhere the integrand is `m q̇²`.
  have hIntegrand : ∀ᵐ τ ∂volume, τ ∈ uIoc τ₀ τ₂ →
      (m / 2 * deriv q τ ^ 2 + (V (q τ) - E)) = m * q' τ ^ 2 := by
    filter_upwards [Measure.ae_ne volume τ₂] with τ hne hτ
    rw [uIoc_of_le hOrder₀₂] at hτ
    have hτ' : τ ∈ Ioo τ₀ τ₂ := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
    rw [(hqDeriv τ hτ').deriv, ← hEn τ (Ioo_subset_Icc_self hτ')]
    ring
  have hKinCont : ContinuousOn (fun τ => m * q' τ ^ 2) (Icc τ₀ τ₂) :=
    continuousOn_const.mul (hq'Cont.pow 2)
  have hInt₀₁ : IntervalIntegrable (fun τ => m * q' τ ^ 2) volume τ₀ τ₁ :=
    (hKinCont.mono (by rw [uIcc_of_le hOrder₀₁]; exact hIcc₀₁)).intervalIntegrable
  have hInt₁₂ : IntervalIntegrable (fun τ => m * q' τ ^ 2) volume τ₁ τ₂ :=
    (hKinCont.mono (by rw [uIcc_of_le hOrder₁₂]; exact hIcc₁₂)).intervalIntegrable
  -- Step 2: outgoing leg.
  have hLeg₁ : ∫ τ in τ₀..τ₁, m * q' τ ^ 2 = ∫ x in a..b, p x := by
    have hEqOn : EqOn (fun τ => m * q' τ ^ 2) (fun τ => (p ∘ q) τ * q' τ) (uIcc τ₀ τ₁) := by
      intro τ hτ
      rw [uIcc_of_le hOrder₀₁] at hτ
      simp only [Function.comp, hpq τ (hIcc₀₁ hτ),
        abs_of_nonneg (mul_nonneg hm.le (hOut τ hτ))]
      ring
    rw [intervalIntegral.integral_congr hEqOn,
      intervalIntegral.integral_comp_mul_deriv''
        (hqCont.mono (by rw [uIcc_of_le hOrder₀₁]; exact hIcc₀₁))
        (fun τ hτ => by
          rw [min_eq_left hOrder₀₁, max_eq_right hOrder₀₁] at hτ
          exact (hqDeriv τ ⟨hτ.1, hτ.2.trans_le hOrder₁₂⟩).hasDerivWithinAt)
        (hq'Cont.mono (by rw [uIcc_of_le hOrder₀₁]; exact hIcc₀₁)) hpCont.continuousOn,
      hStart, hReach]
  -- Step 3: returning leg.
  have hLeg₂ : ∫ τ in τ₁..τ₂, m * q' τ ^ 2 = ∫ x in a..b, p x := by
    have hEqOn : EqOn (fun τ => m * q' τ ^ 2) (fun τ => -((p ∘ q) τ * q' τ))
        (uIcc τ₁ τ₂) := by
      intro τ hτ
      rw [uIcc_of_le hOrder₁₂] at hτ
      simp only [Function.comp, hpq τ (hIcc₁₂ hτ),
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le (hBack τ hτ))]
      ring
    rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_mul_deriv''
        (hqCont.mono (by rw [uIcc_of_le hOrder₁₂]; exact hIcc₁₂))
        (fun τ hτ => by
          rw [min_eq_left hOrder₁₂, max_eq_right hOrder₁₂] at hτ
          exact (hqDeriv τ ⟨hOrder₀₁.trans_lt hτ.1, hτ.2⟩).hasDerivWithinAt)
        (hq'Cont.mono (by rw [uIcc_of_le hOrder₁₂]; exact hIcc₁₂)) hpCont.continuousOn,
      hReach, hReturn, intervalIntegral.integral_symm, neg_neg]
  unfold euclideanActionFrom wkbBarrierIntegral
  rw [intervalIntegral.integral_congr_ae hIntegrand,
    ← intervalIntegral.integral_add_adjacent_intervals hInt₀₁ hInt₁₂, hLeg₁, hLeg₂]
  ring

/-- Quadratic lower bound between two simple turning points:
`V(x) − E ≥ k (x − a)(b − x)` on `[a, b]` for some `k > 0`. -/
theorem barrier_lower_bound (V : ℝ → ℝ) (E a b : ℝ) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    ∃ k > 0, ∀ x ∈ Icc a b, k * ((x - a) * (b - x)) ≤ V x - E := by
  have hVCont : Continuous V := hVDiff.continuous
  have hL : 0 < b - a := sub_pos.2 hab
  -- Near `a`.
  obtain ⟨ε₁, hε₁, hNearA⟩ : ∃ ε > 0, ∀ x, a < x → x < a + ε →
      deriv V a / 2 * (x - a) ≤ V x - E := by
    have hSl := hasDerivAt_iff_tendsto_slope_zero.1 (hVDiff a).hasDerivAt
    have hEv : ∀ᶠ t in 𝓝[≠] (0 : ℝ), deriv V a / 2 < t⁻¹ • (V (a + t) - V a) :=
      hSl.eventually (lt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hEv)
    refine ⟨ε, hε, fun x hx hxε => ?_⟩
    have hd : dist (x - a) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hx)]; linarith
    have h := hBall hd (sub_ne_zero.2 hx.ne')
    have hxa : a + (x - a) = x := by ring
    rw [smul_eq_mul, hxa, hA, inv_mul_eq_div, lt_div_iff₀ (sub_pos.2 hx)] at h
    exact h.le
  -- Near `b`.
  obtain ⟨ε₂, hε₂, hNearB⟩ : ∃ ε > 0, ∀ x, x < b → b - ε < x →
      -deriv V b / 2 * (b - x) ≤ V x - E := by
    have hSl := hasDerivAt_iff_tendsto_slope_zero.1 (hVDiff b).hasDerivAt
    have hEv : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (V (b + t) - V b) < deriv V b / 2 :=
      hSl.eventually (gt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hEv)
    refine ⟨ε, hε, fun x hx hxε => ?_⟩
    have hd : dist (x - b) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.2 hx)]; linarith
    have h := hBall hd (sub_ne_zero.2 hx.ne)
    have hxb : b + (x - b) = x := by ring
    rw [smul_eq_mul, hxb, hB, inv_mul_eq_div, div_lt_iff_of_neg (sub_neg.2 hx)] at h
    nlinarith
  -- In between.
  set K : Set ℝ := Icc (a + ε₁ / 2) (b - ε₂ / 2) with hK
  obtain ⟨c, hc, hMid⟩ : ∃ c > 0, ∀ x ∈ K, c ≤ V x - E := by
    by_cases hNe : K.Nonempty
    · obtain ⟨x₀, hx₀, hMin⟩ :=
        isCompact_Icc.exists_isMinOn hNe (hVCont.sub continuous_const).continuousOn
      refine ⟨V x₀ - E, sub_pos.2 (hInside x₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩),
        fun x hx => isMinOn_iff.1 hMin x hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hNe⟩
  set k₁ : ℝ := deriv V a / 2 / (b - a) with hk₁
  set k₂ : ℝ := -deriv V b / 2 / (b - a) with hk₂
  set k₃ : ℝ := c / (b - a) ^ 2 with hk₃
  have hk₁pos : 0 < k₁ := div_pos (by linarith) hL
  have hk₂pos : 0 < k₂ := div_pos (by linarith) hL
  have hk₃pos : 0 < k₃ := div_pos hc (by positivity)
  refine ⟨min (min k₁ k₂) k₃, lt_min (lt_min hk₁pos hk₂pos) hk₃pos, fun x hx => ?_⟩
  set k := min (min k₁ k₂) k₃ with hkdef
  have hkk₁ : k ≤ k₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hkk₂ : k ≤ k₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hkk₃ : k ≤ k₃ := min_le_right _ _
  have hu : 0 ≤ x - a := sub_nonneg.2 hx.1
  have hv : 0 ≤ b - x := sub_nonneg.2 hx.2
  have hP : 0 ≤ (x - a) * (b - x) := mul_nonneg hu hv
  rcases lt_or_ge x (a + ε₁ / 2) with h1 | h1
  · rcases eq_or_lt_of_le hx.1 with hxa | hxa
    · rw [← hxa, sub_self, zero_mul, mul_zero, hA, sub_self]
    · calc k * ((x - a) * (b - x)) ≤ k₁ * ((x - a) * (b - x)) :=
            mul_le_mul_of_nonneg_right hkk₁ hP
        _ ≤ k₁ * ((x - a) * (b - a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hu) hk₁pos.le
        _ = deriv V a / 2 * (x - a) := by
            simp only [hk₁]; field_simp
        _ ≤ V x - E := hNearA x hxa (by linarith)
  · rcases lt_or_ge (b - ε₂ / 2) x with h2 | h2
    · rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · rw [hxb, sub_self, mul_zero, mul_zero, hB, sub_self]
      · calc k * ((x - a) * (b - x)) ≤ k₂ * ((x - a) * (b - x)) :=
              mul_le_mul_of_nonneg_right hkk₂ hP
          _ ≤ k₂ * ((b - a) * (b - x)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hv) hk₂pos.le
          _ = -deriv V b / 2 * (b - x) := by
              simp only [hk₂]; field_simp
          _ ≤ V x - E := hNearB x hxb (by linarith)
    · have hxK : x ∈ K := ⟨h1, h2⟩
      have hPL : (x - a) * (b - x) ≤ (b - a) ^ 2 := by nlinarith
      calc k * ((x - a) * (b - x)) ≤ k₃ * ((x - a) * (b - x)) :=
            mul_le_mul_of_nonneg_right hkk₃ hP
        _ ≤ k₃ * (b - a) ^ 2 := mul_le_mul_of_nonneg_left hPL hk₃pos.le
        _ = c := by simp only [hk₃]; field_simp
        _ ≤ V x - E := hMid x hxK

/-- The inverse speed `1/√(2(V − E)/m)` is integrable on `[a, b]` under a quadratic lower bound
`V − E ≥ k (x − a)(b − x)`: it is dominated by `C((x − a)^{−1/2} + (b − x)^{−1/2})`. -/
theorem intervalIntegrable_inv_speed (m E a b k : ℝ) (V : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hk : 0 < k) (hVCont : Continuous V) (hB : V b = E)
    (hLower : ∀ x ∈ Icc a b, k * ((x - a) * (b - x)) ≤ V x - E) :
    IntervalIntegrable (fun x => (Real.sqrt (2 * (V x - E) / m))⁻¹) volume a b := by
  have hL : 0 < b - a := sub_pos.2 hab
  set C : ℝ := (Real.sqrt (k * (b - a) / m))⁻¹ with hC
  have hCpos : 0 ≤ C := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hrp : ∀ y : ℝ, 0 < y → y ^ (-(1 / 2 : ℝ)) = (Real.sqrt y)⁻¹ := fun y hy => by
    rw [Real.rpow_neg hy.le, Real.sqrt_eq_rpow]
  have h1 : IntervalIntegrable (fun x => (x - a) ^ (-(1 / 2 : ℝ))) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right a
    simpa using h
  have h2 : IntervalIntegrable (fun x => (b - x) ^ (-(1 / 2 : ℝ))) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left b
    simpa using h.symm
  refine IntervalIntegrable.mono_fun' ((h1.add h2).const_mul C) ?_ ?_
  · have hc : Continuous fun x => Real.sqrt (2 * (V x - E) / m) := by fun_prop
    exact hc.measurable.inv.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hab.le] at hx
    have hu : 0 ≤ x - a := (sub_pos.2 hx.1).le
    have hv : 0 ≤ b - x := sub_nonneg.2 hx.2
    have hBnd : 0 ≤ C * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) :=
      mul_nonneg hCpos (add_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _))
    dsimp only
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · rw [hxb, hB, sub_self, mul_zero, zero_div, Real.sqrt_zero, inv_zero]
      rw [hxb] at hBnd
      exact hBnd
    · have hxIn : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
      have hLow := hLower x hxIn
      have hua : 0 < x - a := sub_pos.2 hx.1
      have hvb : 0 < b - x := sub_pos.2 hxb
      rcases le_total (x - a) (b - x) with huv | huv
      · have hlow : k * (b - a) / m * (x - a) ≤ 2 * (V x - E) / m := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
          nlinarith [mul_le_mul_of_nonneg_left (show b - a ≤ 2 * (b - x) by linarith) (mul_nonneg hk.le hua.le)]
        have hsq : Real.sqrt (k * (b - a) / m) * Real.sqrt (x - a) ≤
            Real.sqrt (2 * (V x - E) / m) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hlow
        have hpos : 0 < Real.sqrt (k * (b - a) / m) * Real.sqrt (x - a) := by positivity
        calc (Real.sqrt (2 * (V x - E) / m))⁻¹
            ≤ (Real.sqrt (k * (b - a) / m) * Real.sqrt (x - a))⁻¹ := inv_anti₀ hpos hsq
          _ = C * (x - a) ^ (-(1 / 2 : ℝ)) := by rw [mul_inv, hrp _ hua]
          _ ≤ C * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hv _)) hCpos
      · have hlow : k * (b - a) / m * (b - x) ≤ 2 * (V x - E) / m := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
          nlinarith [mul_le_mul_of_nonneg_left (show b - a ≤ 2 * (x - a) by linarith) (mul_nonneg hk.le hvb.le)]
        have hsq : Real.sqrt (k * (b - a) / m) * Real.sqrt (b - x) ≤
            Real.sqrt (2 * (V x - E) / m) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hlow
        have hpos : 0 < Real.sqrt (k * (b - a) / m) * Real.sqrt (b - x) := by positivity
        calc (Real.sqrt (2 * (V x - E) / m))⁻¹
            ≤ (Real.sqrt (k * (b - a) / m) * Real.sqrt (b - x))⁻¹ := inv_anti₀ hpos hsq
          _ = C * (b - x) ^ (-(1 / 2 : ℝ)) := by rw [mul_inv, hrp _ hvb]
          _ ≤ C * ((x - a) ^ (-(1 / 2 : ℝ)) + (b - x) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hu _)) hCpos

/-- Half bounce: the inverse of the time function `τ(x) = ∫_a^x dx'/√(2(V − E)/m)` runs from
`a` to `b` in the finite time `T`, is continuous, strictly increasing, and has velocity
`√(2(V(q) − E)/m)` in the interior. -/
private theorem half_bounce (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q : ℝ → ℝ, ContinuousOn q (Icc 0 T) ∧ q 0 = a ∧ q T = b ∧
      (∀ t ∈ Icc 0 T, q t ∈ Icc a b) ∧ (∀ t ∈ Ioo 0 T, q t ∈ Ioo a b) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt q (Real.sqrt (2 * (V (q t) - E) / m)) t) := by
  have hVCont : Continuous V := hVDiff.continuous
  obtain ⟨k, hk, hLower⟩ := barrier_lower_bound V E a b hab hVDiff hA hB hInside hSlopeA hSlopeB
  set s : ℝ → ℝ := fun x => Real.sqrt (2 * (V x - E) / m) with hs
  set g : ℝ → ℝ := fun x => (s x)⁻¹ with hg
  have hsCont : Continuous s := by simp only [hs]; fun_prop
  have hsPos : ∀ x ∈ Ioo a b, 0 < s x := fun x hx =>
    Real.sqrt_pos.2 (div_pos (by linarith [hInside x hx]) hm)
  have hgInt : IntervalIntegrable g volume a b :=
    intervalIntegrable_inv_speed m E a b k V hm hab hk hVCont hB hLower
  have hgMeas : Measurable g := hsCont.measurable.inv
  have hgPos : ∀ x ∈ Ioo a b, 0 < g x := fun x hx => inv_pos.2 (hsPos x hx)
  have hSub : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable g volume x y :=
    fun x hx y hy => hgInt.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  set τf : ℝ → ℝ := fun x => ∫ y in a..x, g y with hτf
  have hτCont : ContinuousOn τf (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hgInt |>.mono_set
        (by rw [uIcc_of_le hab.le]))
    rwa [uIcc_of_le hab.le] at h
  have hτMono : StrictMonoOn τf (Icc a b) := by
    intro x hx y hy hxy
    have hDiff : τf y - τf x = ∫ z in x..y, g z :=
      intervalIntegral.integral_interval_sub_left (hSub a ⟨le_rfl, hab.le⟩ y hy)
        (hSub a ⟨le_rfl, hab.le⟩ x hx)
    have hPos : 0 < ∫ z in x..y, g z :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hSub x hx y hy)
        (fun z hz => hgPos z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩) hxy
    linarith
  have hτDeriv : ∀ x ∈ Ioo a b, HasDerivAt τf (g x) x := by
    intro x hx
    have hgCont : ContinuousAt g x := (hsCont.continuousAt).inv₀ (hsPos x hx).ne'
    exact intervalIntegral.integral_hasDerivAt_right (hSub a ⟨le_rfl, hab.le⟩ x
      (Ioo_subset_Icc_self hx)) hgMeas.stronglyMeasurable.stronglyMeasurableAtFilter hgCont
  have hτa : τf a = 0 := intervalIntegral.integral_same
  set T : ℝ := τf b with hT
  have hTpos : 0 < T := by
    have := hτMono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    rwa [hτa] at this
  set q : ℝ → ℝ := Function.invFunOn τf (Icc a b) with hq
  have hSurj : ∀ t ∈ Icc 0 T, ∃ x ∈ Icc a b, τf x = t := by
    intro t ht
    have h := intermediate_value_Icc hab.le hτCont (by rw [hτa]; exact ht)
    exact h
  have hqMem : ∀ t ∈ Icc 0 T, q t ∈ Icc a b ∧ τf (q t) = t := fun t ht =>
    Function.invFunOn_pos (hSurj t ht)
  have hqLeft : ∀ x ∈ Icc a b, q (τf x) = x := fun x hx =>
    hτMono.injOn.leftInvOn_invFunOn hx
  have hq0 : q 0 = a := by rw [← hτa]; exact hqLeft a ⟨le_rfl, hab.le⟩
  have hqT : q T = b := hqLeft b ⟨hab.le, le_rfl⟩
  have hqMono : StrictMonoOn q (Icc 0 T) := by
    intro x hx y hy hxy
    by_contra hNot
    rw [not_lt] at hNot
    have hle := hτMono.le_iff_le (hqMem y hy).1 (hqMem x hx).1 |>.2 hNot
    rw [(hqMem y hy).2, (hqMem x hx).2] at hle
    linarith
  have hqImage : q '' Icc 0 T = Icc a b := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (hqMem t ht).1
    · intro hx
      refine ⟨τf x, ⟨?_, ?_⟩, hqLeft x hx⟩
      · rw [← hτa]; exact hτMono.monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1
      · exact hτMono.monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2
  have hqInt : ∀ t ∈ Ioo 0 T, q t ∈ Ioo a b := by
    intro t ht
    have hm' := hqMem t (Ioo_subset_Icc_self ht)
    refine ⟨lt_of_le_of_ne hm'.1.1 ?_, lt_of_le_of_ne hm'.1.2 ?_⟩
    · intro hEq
      have := hm'.2
      rw [← hEq, hτa] at this
      linarith [ht.1]
    · intro hEq
      have := hm'.2
      rw [hEq] at this
      linarith [ht.2]
  have hqContAt : ∀ t ∈ Ioo 0 T, ContinuousAt q t := fun t ht =>
    hqMono.continuousAt_of_image_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      (by rw [hqImage]; exact Icc_mem_nhds (hqInt t ht).1 (hqInt t ht).2)
  have hqCont : ContinuousOn q (Icc 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      have h := hqMono.continuousWithinAt_right_of_image_mem_nhdsWithin (Icc_mem_nhdsGE hTpos)
        (by rw [hqImage, hq0]; exact Icc_mem_nhdsGE hab)
      exact h.mono Icc_subset_Ici_self
    rcases eq_or_lt_of_le ht.2 with hT' | hT'
    · rw [hT']
      have h := hqMono.continuousWithinAt_left_of_image_mem_nhdsWithin (Icc_mem_nhdsLE hTpos)
        (by rw [hqImage, hqT]; exact Icc_mem_nhdsLE hab)
      exact h.mono Icc_subset_Iic_self
    · exact (hqContAt t ⟨h0, hT'⟩).continuousWithinAt
  refine ⟨T, hTpos, q, hqCont, hq0, hqT, fun t ht => (hqMem t ht).1, hqInt, fun t ht => ?_⟩
  have hD := HasDerivAt.of_local_left_inverse (hqContAt t ht) (hτDeriv (q t) (hqInt t ht))
    (hgPos (q t) (hqInt t ht)).ne'
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy =>
      (hqMem y (Ioo_subset_Icc_self hy)).2)
  simpa [hg, hs] using hD

/-- A bounce of half-period `T` between `a` and `b`: `q` with velocity `q'` solves
`m q̈ = V'(q)` on `(0, 2T)`, is continuous with its velocity on `[0, 2T]`, starts at rest at
`a`, reaches `b` at `τ = T`, returns to `a` at `τ = 2T`, moving out on `[0, T]` and back on
`[T, 2T]`. -/
def IsBounce (m : ℝ) (V : ℝ → ℝ) (a b T : ℝ) (q q' : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Ioo 0 (2 * T), HasDerivAt q (q' τ) τ ∧ HasDerivAt q' (deriv V (q τ) / m) τ) ∧
  ContinuousOn q (Icc 0 (2 * T)) ∧ ContinuousOn q' (Icc 0 (2 * T)) ∧
  q 0 = a ∧ q' 0 = 0 ∧ q T = b ∧ q (2 * T) = a ∧
  (∀ τ ∈ Icc 0 T, 0 ≤ q' τ) ∧ (∀ τ ∈ Icc T (2 * T), q' τ ≤ 0)

/-- **Existence of the bounce.** For a `C¹` barrier with simple turning points `a < b` at
energy `E` there is a bounce: a solution of `m q̈ = V'(q)` that leaves `a` at rest, reaches
`b` and returns, in finite imaginary time `2T`. -/
theorem exists_bounce (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hV'Cont : Continuous (deriv V)) (hA : V a = E)
    (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a)
    (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce m V a b T q q' := by
  have hVCont : Continuous V := hVDiff.continuous
  obtain ⟨T, hT, q, hqCont, hq0, hqT, hqMem, hqInt, hqDeriv⟩ :=
    half_bounce m E a b V hm hab hVDiff hA hB hInside hSlopeA hSlopeB
  set s : ℝ → ℝ := fun x => Real.sqrt (2 * (V x - E) / m) with hs
  have hsCont : Continuous s := by simp only [hs]; fun_prop
  have hsPos : ∀ x ∈ Ioo a b, 0 < s x := fun x hx =>
    Real.sqrt_pos.2 (div_pos (by linarith [hInside x hx]) hm)
  have hsDeriv : ∀ x ∈ Ioo a b, HasDerivAt s (deriv V x / (m * s x)) x := by
    intro x hx
    have hIn : HasDerivAt (fun y => 2 * (V y - E) / m) (2 * deriv V x / m) x :=
      (((hVDiff x).hasDerivAt.sub_const E).const_mul 2).div_const m
    have hNe : 2 * (V x - E) / m ≠ 0 := (div_pos (by linarith [hInside x hx]) hm).ne'
    refine (hIn.sqrt hNe).congr_deriv ?_
    have hsx : s x ≠ 0 := (hsPos x hx).ne'
    simp only [hs] at hsx ⊢
    field_simp
  set v : ℝ → ℝ := fun t => s (q t) with hv
  have hvCont : ContinuousOn v (Icc 0 T) := hsCont.comp_continuousOn hqCont
  have hqDeriv' : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t := hqDeriv
  have hvDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (deriv V (q t) / m) t := by
    intro t ht
    refine ((hsDeriv (q t) (hqInt t ht)).comp t (hqDeriv' t ht)).congr_deriv ?_
    have hsx : s (q t) ≠ 0 := (hsPos (q t) (hqInt t ht)).ne'
    simp only [hv]
    field_simp
  have hs0 : ∀ x, V x = E → s x = 0 := fun x hx => by
    simp only [hs, hx, sub_self, mul_zero, zero_div, Real.sqrt_zero]
  have hv0 : v 0 = 0 := by simp only [hv, hq0]; exact hs0 a hA
  have hvT : v T = 0 := by simp only [hv, hqT]; exact hs0 b hB
  have hvNonneg : ∀ t, 0 ≤ v t := fun t => Real.sqrt_nonneg _
  -- One-sided derivatives at the far turning point `τ = T`.
  have hNhds : 𝓝[Ioo 0 T] T = 𝓝[<] T := nhdsWithin_Ioo_eq_nhdsLT hT
  have hIooMem : Ioo 0 T ∈ 𝓝[<] T := by rw [← hNhds]; exact self_mem_nhdsWithin
  have hqLeftT : HasDerivWithinAt q 0 (Iic T) T := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hqDeriv' t ht).differentiableAt.differentiableWithinAt)
      ((hqCont T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self) hIooMem ?_
    have hLim : Tendsto v (𝓝[<] T) (𝓝 0) := by
      have h := ((hvCont T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
      rw [hNhds, hvT] at h
      exact h
    refine hLim.congr' ?_
    filter_upwards [hIooMem] with t ht
    exact ((hqDeriv' t ht).deriv).symm
  have hvLeftT : HasDerivWithinAt v (deriv V b / m) (Iic T) T := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hvDeriv t ht).differentiableAt.differentiableWithinAt)
      ((hvCont T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self) hIooMem ?_
    have hAccCont : ContinuousOn (fun t => deriv V (q t) / m) (Icc 0 T) :=
      (hV'Cont.comp_continuousOn hqCont).div_const m
    have hLim : Tendsto (fun t => deriv V (q t) / m) (𝓝[<] T) (𝓝 (deriv V b / m)) := by
      have h := ((hAccCont T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
      rw [hNhds, hqT] at h
      exact h
    refine hLim.congr' ?_
    filter_upwards [hIooMem] with t ht
    exact ((hvDeriv t ht).deriv).symm
  -- Reflection at `τ = T`.
  set Q : ℝ → ℝ := fun τ => if τ ≤ T then q τ else q (2 * T - τ) with hQ
  set P : ℝ → ℝ := fun τ => if τ ≤ T then v τ else -v (2 * T - τ) with hP
  have hTT : 2 * T - T = T := by ring
  have hRefl : ∀ τ ∈ Icc T (2 * T), 2 * T - τ ∈ Icc 0 T := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hQright : EqOn Q (fun τ => q (2 * T - τ)) (Ici T) := by
    intro τ hτ
    by_cases hle : τ ≤ T
    · have hEq : τ = T := le_antisymm hle hτ
      rw [hEq]
      simp [hQ, hTT]
    · simp [hQ, hle]
  have hPright : EqOn P (fun τ => -v (2 * T - τ)) (Ici T) := by
    intro τ hτ
    by_cases hle : τ ≤ T
    · have hEq : τ = T := le_antisymm hle hτ
      rw [hEq]
      simp [hP, hTT, hvT]
    · simp [hP, hle]
  have hQleft : EqOn Q q (Iic T) := fun τ hτ => by simp [hQ, show τ ≤ T from hτ]
  have hPleft : EqOn P v (Iic T) := fun τ hτ => by simp [hP, show τ ≤ T from hτ]
  -- Derivatives on `(0, 2T)`.
  have hDeriv : ∀ τ ∈ Ioo 0 (2 * T),
      HasDerivAt Q (P τ) τ ∧ HasDerivAt P (deriv V (Q τ) / m) τ := by
    intro τ hτ
    rcases lt_trichotomy τ T with hlt | heq | hgt
    · have hEvQ : Q =ᶠ[𝓝 τ] q := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun σ hσ =>
        hQleft (mem_Iic.2 (le_of_lt hσ))
      have hEvP : P =ᶠ[𝓝 τ] v := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun σ hσ =>
        hPleft (mem_Iic.2 (le_of_lt hσ))
      rw [hPleft (mem_Iic.2 hlt.le), hQleft (mem_Iic.2 hlt.le)]
      exact ⟨(hqDeriv' τ ⟨hτ.1, hlt⟩).congr_of_eventuallyEq hEvQ,
        (hvDeriv τ ⟨hτ.1, hlt⟩).congr_of_eventuallyEq hEvP⟩
    · subst heq
      rw [hPleft (mem_Iic.2 le_rfl), hQleft (mem_Iic.2 le_rfl), hvT, hqT]
      -- Left and right pieces.
      have hqL' : HasDerivWithinAt q 0 (Iic τ) (2 * τ - τ) := by rw [hTT]; exact hqLeftT
      have hvL' : HasDerivWithinAt v (deriv V b / m) (Iic τ) (2 * τ - τ) := by
        rw [hTT]; exact hvLeftT
      have hMaps : MapsTo (fun σ => 2 * τ - σ) (Ici τ) (Iic τ) := fun σ hσ => by
        simp only [mem_Iic]; linarith [show τ ≤ σ from hσ]
      have hLin : HasDerivWithinAt (fun σ => 2 * τ - σ) (-1) (Ici τ) τ := by
        simpa using ((hasDerivAt_id τ).const_sub (2 * τ)).hasDerivWithinAt
      have hQR : HasDerivWithinAt Q 0 (Ici τ) τ := by
        have h := hqL'.comp τ hLin hMaps
        refine (h.congr_deriv (by ring)).congr hQright ?_
        exact hQright (mem_Ici.2 le_rfl)
      have hQL : HasDerivWithinAt Q 0 (Iic τ) τ := hqLeftT.congr hQleft (hQleft (mem_Iic.2 le_rfl))
      have hPR : HasDerivWithinAt P (deriv V b / m) (Ici τ) τ := by
        have h := (hvL'.comp τ hLin hMaps).neg
        refine (h.congr_deriv (by ring)).congr hPright ?_
        exact hPright (mem_Ici.2 le_rfl)
      have hPL : HasDerivWithinAt P (deriv V b / m) (Iic τ) τ :=
        hvLeftT.congr hPleft (hPleft (mem_Iic.2 le_rfl))
      refine ⟨?_, ?_⟩
      · have h := hQL.union hQR
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
      · have h := hPL.union hPR
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
    · have hσ : 2 * T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith⟩
      have hEvQ : Q =ᶠ[𝓝 τ] fun σ => q (2 * T - σ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun σ hσ' => hQright (mem_Ici.2 (le_of_lt hσ'))
      have hEvP : P =ᶠ[𝓝 τ] fun σ => -v (2 * T - σ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun σ hσ' => hPright (mem_Ici.2 (le_of_lt hσ'))
      rw [hPright (mem_Ici.2 hgt.le), hQright (mem_Ici.2 hgt.le)]
      refine ⟨?_, ?_⟩
      · have h := (hqDeriv' (2 * T - τ) hσ).comp_const_sub (2 * T) τ
        exact (h.congr_deriv rfl).congr_of_eventuallyEq hEvQ
      · have h := ((hvDeriv (2 * T - τ) hσ).comp_const_sub (2 * T) τ).neg
        exact (h.congr_deriv (by ring)).congr_of_eventuallyEq hEvP
  -- Continuity on `[0, 2T]`.
  have hUnion : Icc 0 T ∪ Icc T (2 * T) = Icc 0 (2 * T) :=
    Icc_union_Icc_eq_Icc hT.le (by linarith)
  have hReflCont : ContinuousOn (fun τ => 2 * T - τ) (Icc T (2 * T)) := by fun_prop
  have hQCont : ContinuousOn Q (Icc 0 (2 * T)) := by
    rw [← hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hqCont.congr fun τ hτ => hQleft (mem_Iic.2 hτ.2)
    · exact (hqCont.comp hReflCont hRefl).congr fun τ hτ => hQright (mem_Ici.2 hτ.1)
  have hPCont : ContinuousOn P (Icc 0 (2 * T)) := by
    rw [← hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hvCont.congr fun τ hτ => hPleft (mem_Iic.2 hτ.2)
    · exact ((hvCont.comp hReflCont hRefl).neg).congr fun τ hτ => hPright (mem_Ici.2 hτ.1)
  refine ⟨T, hT, Q, P, hDeriv, hQCont, hPCont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQleft (show (0:ℝ) ∈ Iic T from hT.le)]; exact hq0
  · rw [hPleft (show (0:ℝ) ∈ Iic T from hT.le)]; exact hv0
  · rw [hQleft (mem_Iic.2 le_rfl)]; exact hqT
  · rw [hQright (show 2 * T ∈ Ici T by simp only [mem_Ici]; linarith)]
    simp only [sub_self]
    exact hq0
  · intro τ hτ
    rw [hPleft (mem_Iic.2 hτ.2)]
    exact hvNonneg τ
  · intro τ hτ
    rw [hPright (mem_Ici.2 hτ.1)]
    exact neg_nonpos.2 (hvNonneg _)

/-- The Euclidean action (measured from `E`) of any bounce between turning points `a` and `b`
is `2 ∫_a^b √(2m(V − E))`. -/
theorem bounce_action_of_isBounce (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hT : 0 < T)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hBounce : IsBounce m V a b T q q') :
    euclideanActionFrom m E V q 0 (2 * T) = 2 * wkbBarrierIntegral m E V a b := by
  obtain ⟨hDeriv, hqCont, hq'Cont, hq0, hq'0, hqT, hq2T, hOut, hBack⟩ := hBounce
  exact bounce_action_eq_twice_wkb_of_interior m E a b V (deriv V) q q'
    (fun τ => deriv V (q τ) / m) 0 T (2 * T) hm hT.le (by linarith)
    (fun x => (hVDiff x).hasDerivAt) hqCont hq'Cont (fun τ hτ => (hDeriv τ hτ).1)
    (fun τ hτ => (hDeriv τ hτ).2) (fun τ _ => by field_simp) hq0 hq'0 hA hqT hq2T hOut hBack

/-- **Bounce action without a path hypothesis.** For a `C¹` barrier with simple turning points
`a < b` at energy `E`, a bounce exists and its Euclidean action (measured from `E`) is the WKB
barrier integral `2 ∫_a^b √(2m(V − E)) dx`. -/
theorem exists_bounce_action_eq_twice_wkb (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hVDiff : Differentiable ℝ V) (hV'Cont : Continuous (deriv V))
    (hA : V a = E) (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x)
    (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce m V a b T q q' ∧
      euclideanActionFrom m E V q 0 (2 * T) = 2 * wkbBarrierIntegral m E V a b := by
  obtain ⟨T, hT, q, q', hBounce⟩ :=
    exists_bounce m E a b V hm hab hVDiff hV'Cont hA hB hInside hSlopeA hSlopeB
  exact ⟨T, hT, q, q', hBounce, bounce_action_of_isBounce m E a b T V q q' hm hT hVDiff hA hBounce⟩

end Coelestis.RateTheory
