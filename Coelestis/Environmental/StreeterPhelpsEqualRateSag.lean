import Englib.Environmental.River
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Equal-rate oxygen sag and repeated sags under a variable reaeration rate (EG-05)

Theory. Streeter-Phelps oxygen balance `D' = k L e^(-k t) - r D`.

Main results.
* `englib_deficit_initial`: the imported closed form gives the prescribed initial deficit at `t = 0`.
* `englib_deficit_equal_rates`: at `r = k` the imported closed form evaluates to `D₀ e^(-k t)`,
  because Lean's `x / 0 = 0`; `englib_deficit_equal_rates_not_solution` shows that this is not a
  solution when `k L ≠ 0`. The hypothesis `r ≠ k` of the imported theorem is therefore needed.
* For `r = k > 0`, `L > 0` the true solution `(D₀ + k L t) e^(-k t)` has the unique global maximum
  `L e^(-k t_c)` at `t_c = 1/k - D₀/(k L)`; `t_c > 0` exactly when `D₀ < L`; otherwise the deficit
  decreases on `[0, ∞)`.
* `variable_reaeration_many_sags`: with a continuous positive time-dependent reaeration rate the
  same balance can have infinitely many separate oxygen sags, so the single-sag statement needs
  constant rates (or some other restriction).

Proof sketch. `D'(t) = k² L e^(-k t) (t_c - t)`. For the counterexample take
`D(t) = (7 - e^(-t) (sin t + cos t))/8`, so `D' = e^(-t) sin t / 4`, and solve the balance for `r`.

Not covered: sufficient conditions on variable rates for a single sag, spatial dispersion,
distributed sources.

Catalogue id: EG-05. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

open Set

/-- Oxygen deficit for equal decay and reaeration rates. -/
noncomputable def equalRateDeficit (k L D₀ t : ℝ) : ℝ :=
  (D₀ + k * L * t) * Real.exp (-(k * t))

/-- Critical time for equal rates. -/
noncomputable def equalRateCriticalTime (k L D₀ : ℝ) : ℝ :=
  1 / k - D₀ / (k * L)

private theorem equal_rate_balance_derivative (k L D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k * (L * Real.exp (-(k * t))) - k * equalRateDeficit k L D₀ t) t := by
  have hExp := (((hasDerivAt_id t).const_mul k).neg).exp
  have hLinear := ((hasDerivAt_id t).const_mul (k * L)).const_add D₀
  convert hLinear.mul hExp using 1
  · rfl
  · simp only [equalRateDeficit, id_eq, Pi.neg_apply]
    ring

private theorem equal_rate_time_scaled {k L : ℝ} (hk : k ≠ 0) (hL : L ≠ 0) (D₀ : ℝ) :
    k * L * equalRateCriticalTime k L D₀ = L - D₀ := by
  unfold equalRateCriticalTime
  field_simp [hk, hL] <;> ring

/-- The imported deficit at time zero is the prescribed initial deficit. -/
theorem englib_deficit_initial (k r L D₀ : ℝ) :
    Englib.River.deficit k r L D₀ 0 = D₀ := by
  simp [Englib.River.deficit]

/-- The imported formula at `r = k` drops the source term. -/
theorem englib_deficit_equal_rates (k L D₀ t : ℝ) :
    Englib.River.deficit k k L D₀ t = D₀ * Real.exp (-(k * t)) := by
  simp [Englib.River.deficit]

/-- The imported formula at `r = k` does not solve the oxygen balance. -/
theorem englib_deficit_equal_rates_not_solution (k L D₀ : ℝ) (hSource : k * L ≠ 0) :
    ¬ HasDerivAt (Englib.River.deficit k k L D₀)
      (k * (L * Real.exp (-(k * 0))) - k * Englib.River.deficit k k L D₀ 0) 0 := by
  intro hModel
  have hRight : HasDerivAt (Englib.River.deficit k k L D₀)
      (D₀ * (Real.exp (-(k * 0)) * -k)) 0 := by
    rw [show Englib.River.deficit k k L D₀ = fun t => D₀ * Real.exp (-(k * t)) from
      funext (englib_deficit_equal_rates k L D₀)]
    simpa only [id_eq, Pi.neg_apply, mul_one] using ((((hasDerivAt_id (0 : ℝ)).const_mul k).neg).exp).const_mul D₀
  have hSame := hModel.unique hRight
  simp only [englib_deficit_equal_rates, mul_zero, neg_zero, Real.exp_zero, mul_one, one_mul] at hSame
  exact hSource (by nlinarith only [hSame])

/-- Factorised derivative of the equal-rate deficit. -/
theorem hasDerivAt_equalRateDeficit {k L : ℝ} (hk : k ≠ 0) (hL : L ≠ 0) (D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k ^ 2 * L * Real.exp (-(k * t)) * (equalRateCriticalTime k L D₀ - t)) t := by
  convert equal_rate_balance_derivative k L D₀ t using 1
  unfold equalRateCriticalTime equalRateDeficit
  field_simp [hk, hL]
  ring

/-- The equal-rate deficit solves the oxygen balance. -/
theorem equalRateDeficit_balance (k L D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k * (L * Real.exp (-(k * t))) - k * equalRateDeficit k L D₀ t) t := by
  exact equal_rate_balance_derivative k L D₀ t

/-- The equal-rate critical time is positive exactly when the initial deficit is below `L`. -/
theorem equalRateCriticalTime_pos_iff {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    0 < equalRateCriticalTime k L D₀ ↔ D₀ < L := by
  have hScale := equal_rate_time_scaled hk.ne' hL.ne' D₀
  have hPositive := mul_pos hk hL
  constructor
  · intro h
    have h' := mul_pos hPositive h
    linarith only [hScale, h']
  · intro h
    by_contra! hTime
    have h' := mul_nonpos_of_nonneg_of_nonpos hPositive.le hTime
    linarith only [hScale, h', h]

/-- The deficit rises up to the critical time. -/
theorem equalRateDeficit_strictMonoOn {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    StrictMonoOn (equalRateDeficit k L D₀) (Iic (equalRateCriticalTime k L D₀)) := by
  have hCont : Continuous (equalRateDeficit k L D₀) := by unfold equalRateDeficit; fun_prop
  apply strictMonoOn_of_deriv_pos (convex_Iic _) hCont.continuousOn
  rw [interior_Iic]
  intro x hx
  rw [(hasDerivAt_equalRateDeficit hk.ne' hL.ne' D₀ x).deriv]
  have hGap : 0 < equalRateCriticalTime k L D₀ - x := sub_pos.mpr hx
  positivity

/-- The deficit falls after the critical time. -/
theorem equalRateDeficit_strictAntiOn {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    StrictAntiOn (equalRateDeficit k L D₀) (Ici (equalRateCriticalTime k L D₀)) := by
  have hCont : Continuous (equalRateDeficit k L D₀) := by unfold equalRateDeficit; fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Ici _) hCont.continuousOn
  rw [interior_Ici]
  intro x hx
  rw [(hasDerivAt_equalRateDeficit hk.ne' hL.ne' D₀ x).deriv]
  have hGap : equalRateCriticalTime k L D₀ - x < 0 := sub_neg.mpr hx
  exact mul_neg_of_pos_of_neg (by positivity) hGap

/-- Unique global maximum of the equal-rate deficit, with its value. -/
theorem equalRateDeficit_critical {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    equalRateDeficit k L D₀ (equalRateCriticalTime k L D₀) =
        L * Real.exp (-(k * equalRateCriticalTime k L D₀)) ∧
      ∀ t, t ≠ equalRateCriticalTime k L D₀ →
        equalRateDeficit k L D₀ t < equalRateDeficit k L D₀ (equalRateCriticalTime k L D₀) := by
  constructor
  · unfold equalRateDeficit
    have hTime := equal_rate_time_scaled hk.ne' hL.ne' D₀
    rw [show D₀ + k * L * equalRateCriticalTime k L D₀ = L by linarith only [hTime]]
  · intro t hNe
    rcases lt_or_gt_of_ne hNe with h | h
    · exact equalRateDeficit_strictMonoOn hk hL D₀ h.le (show equalRateCriticalTime k L D₀ ∈ Iic _ by simp) h
    · exact equalRateDeficit_strictAntiOn hk hL D₀ (show equalRateCriticalTime k L D₀ ∈ Ici _ by simp) h.le h

/-- With initial deficit at least `L` there is no interior sag. -/
theorem equalRateDeficit_no_sag {k L D₀ : ℝ} (hk : 0 < k) (hL : 0 < L) (hD : L ≤ D₀) :
    StrictAntiOn (equalRateDeficit k L D₀) (Ici 0) := by
  apply (equalRateDeficit_strictAntiOn hk hL D₀).mono
  intro t ht
  have hTime : equalRateCriticalTime k L D₀ ≤ 0 := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hD) ((equalRateCriticalTime_pos_iff hk hL D₀).mp h)
  exact hTime.trans ht

/-- **Counterexample.** With decay rate `1`, ultimate demand `1` and a continuous positive
reaeration rate `r(t)` on `[0, ∞)`, the oxygen balance has a solution that rises on every interval
`[2nπ, (2n+1)π]` and falls on every `[(2n+1)π, (2n+2)π]`. -/
theorem variable_reaeration_many_sags :
    ∃ r D : ℝ → ℝ, ContinuousOn r (Ici 0) ∧ (∀ t, 0 ≤ t → 0 < r t) ∧ D 0 = 3 / 4 ∧
      (∀ t, 0 ≤ t → HasDerivAt D (1 * (1 * Real.exp (-(1 * t))) - r t * D t) t) ∧
      ∀ n : ℕ,
        StrictMonoOn D (Icc ((n : ℝ) * (2 * Real.pi)) ((n : ℝ) * (2 * Real.pi) + Real.pi)) ∧
          StrictAntiOn D (Icc ((n : ℝ) * (2 * Real.pi) + Real.pi)
            ((n : ℝ) * (2 * Real.pi) + 2 * Real.pi)) := by
  let D (t : ℝ) := (7 - Real.exp (-t) * (Real.sin t + Real.cos t)) / 8
  let slope (t : ℝ) := Real.exp (-t) * Real.sin t / 4
  let r (t : ℝ) := (Real.exp (-t) - slope t) / D t
  have hD (t : ℝ) : HasDerivAt D (slope t) t := by
    have hExp := (hasDerivAt_id t).neg.exp
    have hSinCos := (Real.hasDerivAt_sin t).add (Real.hasDerivAt_cos t)
    convert ((hExp.mul hSinCos).const_sub (7 : ℝ)).div_const 8 using 1
    · funext x
      simp [D]
    · simp only [slope, id_eq, Pi.neg_apply, Pi.add_apply]
      ring
  have hDPositive (t : ℝ) (ht : 0 ≤ t) : 0 < D t := by
    have hExp : Real.exp (-t) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
    have hWave : Real.sin t + Real.cos t ≤ 2 := by
      linarith only [Real.sin_le_one t, Real.cos_le_one t]
    have hProduct := mul_le_mul_of_nonneg_left hWave (Real.exp_nonneg (-t))
    unfold D
    linarith only [hExp, hProduct]
  have hDCont : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  refine ⟨r, D, ?_, ?_, by norm_num [D], ?_, ?_⟩
  · exact (show Continuous (fun t : ℝ => Real.exp (-t) - slope t) by unfold slope; fun_prop).continuousOn.div
      hDCont.continuousOn (fun t ht => (hDPositive t ht).ne')
  · intro t ht
    have hSin := Real.sin_le_one t
    have hExp := Real.exp_pos (-t)
    have hScaled := mul_le_mul_of_nonneg_left hSin hExp.le
    exact div_pos (by dsimp [slope]; linarith only [hExp, hScaled]) (hDPositive t ht)
  · intro t ht
    convert hD t using 1
    unfold r
    simp only [one_mul]
    field_simp [(hDPositive t ht).ne']
    ring
  · intro n
    let a := (n : ℝ) * (2 * Real.pi)
    have hPeriod (u : ℝ) : Real.sin (u + a) = Real.sin u := Real.sin_add_nat_mul_two_pi u n
    constructor
    · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hDCont.continuousOn
      rw [interior_Icc]
      intro t ht
      rw [(hD t).deriv]
      have hSin : 0 < Real.sin t := by
        have hArg := Real.sin_pos_of_pos_of_lt_pi
          (show 0 < t - a by exact sub_pos.mpr ht.1)
          (show t - a < Real.pi by linarith only [ht.2])
        rw [← hPeriod, sub_add_cancel] at hArg
        exact hArg
      exact div_pos (mul_pos (Real.exp_pos _) hSin) (by norm_num)
    · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hDCont.continuousOn
      rw [interior_Icc]
      intro t ht
      rw [(hD t).deriv]
      have hSin : Real.sin t < 0 := by
        let u := t - a - Real.pi
        have hArg : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi
          (by dsimp [u, a]; linarith only [ht.1]) (by dsimp [u, a]; linarith only [ht.2])
        have hT : t = (u + Real.pi) + a := by dsimp [u]; ring
        rw [hT, hPeriod, Real.sin_add_pi]
        exact neg_lt_zero.mpr hArg
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hSin) (by norm_num)

end Coelestis.Environmental
