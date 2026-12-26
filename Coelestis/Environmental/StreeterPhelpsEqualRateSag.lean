import Englib.Environmental.River
import Mathlib.Tactic

/-!
# Equal-rate oxygen sag and repeated sags under a variable reaeration rate (EG-05)

Theory. Streeter-Phelps oxygen balance `D' = k L e^(-k t) - r D`.

Main results.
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
`D(t) = 1 - e^(-t) (sin t + cos t)/4`, so `D' = e^(-t) sin t / 2`, and solve the balance for `r`.

Not covered: sufficient conditions on variable rates for a single sag, spatial dispersion,
distributed sources.

Catalogue id: EG-05. Draft author: Claude Opus 5.6. Unbuilt.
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

/-- The imported formula at `r = k` drops the source term. -/
theorem englib_deficit_equal_rates (k L D₀ t : ℝ) :
    Englib.River.deficit k k L D₀ t = D₀ * Real.exp (-(k * t)) := by
  simp [Englib.River.deficit]

/-- The imported formula at `r = k` does not solve the oxygen balance. -/
theorem englib_deficit_equal_rates_not_solution (k L D₀ : ℝ) (hSource : k * L ≠ 0) :
    ¬ HasDerivAt (Englib.River.deficit k k L D₀)
      (k * (L * Real.exp (-(k * 0))) - k * Englib.River.deficit k k L D₀ 0) 0 := by
  intro hODE
  have hFun : Englib.River.deficit k k L D₀ = fun t => D₀ * Real.exp (-(k * t)) :=
    funext fun t => englib_deficit_equal_rates k L D₀ t
  rw [hFun] at hODE
  have hTrue : HasDerivAt (fun t : ℝ => D₀ * Real.exp (-(k * t)))
      (D₀ * (Real.exp (-(k * 0)) * -(k * 1))) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul k).fun_neg).exp).const_mul D₀
  have hEq := hODE.unique hTrue
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, one_mul] at hEq
  exact hSource (by linarith)

/-- Factorised derivative of the equal-rate deficit. -/
theorem hasDerivAt_equalRateDeficit {k L : ℝ} (hk : k ≠ 0) (hL : L ≠ 0) (D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k ^ 2 * L * Real.exp (-(k * t)) * (equalRateCriticalTime k L D₀ - t)) t := by
  have hLin : HasDerivAt (fun s : ℝ => D₀ + k * L * s) (k * L * 1) t :=
    ((hasDerivAt_id' t).const_mul (k * L)).const_add D₀
  have hExp : HasDerivAt (fun s : ℝ => Real.exp (-(k * s)))
      (Real.exp (-(k * t)) * -(k * 1)) t :=
    (((hasDerivAt_id' t).const_mul k).fun_neg).exp
  have hProd := hLin.fun_mul hExp
  have hRate : k * L * 1 * Real.exp (-(k * t)) +
      (D₀ + k * L * t) * (Real.exp (-(k * t)) * -(k * 1)) =
      k ^ 2 * L * Real.exp (-(k * t)) * (equalRateCriticalTime k L D₀ - t) := by
    unfold equalRateCriticalTime
    field_simp <;> ring
  exact hProd.congr_deriv hRate

/-- The equal-rate deficit solves the oxygen balance. -/
theorem equalRateDeficit_balance (k L D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k * (L * Real.exp (-(k * t))) - k * equalRateDeficit k L D₀ t) t := by
  have hLin : HasDerivAt (fun s : ℝ => D₀ + k * L * s) (k * L * 1) t :=
    ((hasDerivAt_id' t).const_mul (k * L)).const_add D₀
  have hExp : HasDerivAt (fun s : ℝ => Real.exp (-(k * s)))
      (Real.exp (-(k * t)) * -(k * 1)) t :=
    (((hasDerivAt_id' t).const_mul k).fun_neg).exp
  have hRate : k * L * 1 * Real.exp (-(k * t)) +
      (D₀ + k * L * t) * (Real.exp (-(k * t)) * -(k * 1)) =
      k * (L * Real.exp (-(k * t))) - k * equalRateDeficit k L D₀ t := by
    unfold equalRateDeficit
    ring
  exact (hLin.fun_mul hExp).congr_deriv hRate

/-- The equal-rate critical time is positive exactly when the initial deficit is below `L`. -/
theorem equalRateCriticalTime_pos_iff {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    0 < equalRateCriticalTime k L D₀ ↔ D₀ < L := by
  have hForm : equalRateCriticalTime k L D₀ = (L - D₀) / (k * L) := by
    unfold equalRateCriticalTime
    field_simp
  rw [hForm, div_pos_iff_of_pos_right (mul_pos hk hL), sub_pos]

/-- The deficit rises up to the critical time. -/
theorem equalRateDeficit_strictMonoOn {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    StrictMonoOn (equalRateDeficit k L D₀) (Iic (equalRateCriticalTime k L D₀)) := by
  have hd := hasDerivAt_equalRateDeficit hk.ne' hL.ne' D₀
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Iic] at ht
  rw [(hd t).deriv]
  exact mul_pos (by positivity) (sub_pos.mpr ht)

/-- The deficit falls after the critical time. -/
theorem equalRateDeficit_strictAntiOn {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    StrictAntiOn (equalRateDeficit k L D₀) (Ici (equalRateCriticalTime k L D₀)) := by
  have hd := hasDerivAt_equalRateDeficit hk.ne' hL.ne' D₀
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(hd t).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht)

/-- Unique global maximum of the equal-rate deficit, with its value. -/
theorem equalRateDeficit_critical {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    equalRateDeficit k L D₀ (equalRateCriticalTime k L D₀) =
        L * Real.exp (-(k * equalRateCriticalTime k L D₀)) ∧
      ∀ t, t ≠ equalRateCriticalTime k L D₀ →
        equalRateDeficit k L D₀ t < equalRateDeficit k L D₀ (equalRateCriticalTime k L D₀) := by
  constructor
  · have hCoeff : D₀ + k * L * equalRateCriticalTime k L D₀ = L := by
      unfold equalRateCriticalTime
      field_simp <;> ring
    unfold equalRateDeficit
    rw [hCoeff]
  · intro t hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact equalRateDeficit_strictMonoOn hk hL D₀ (mem_Iic.mpr hlt.le) self_mem_Iic hlt
    · exact equalRateDeficit_strictAntiOn hk hL D₀ self_mem_Ici (mem_Ici.mpr hgt.le) hgt

/-- With initial deficit at least `L` there is no interior sag. -/
theorem equalRateDeficit_no_sag {k L D₀ : ℝ} (hk : 0 < k) (hL : 0 < L) (hD : L ≤ D₀) :
    StrictAntiOn (equalRateDeficit k L D₀) (Ici 0) := by
  have hNonpos : equalRateCriticalTime k L D₀ ≤ 0 :=
    not_lt.mp fun h => absurd ((equalRateCriticalTime_pos_iff hk hL D₀).mp h) (not_lt.mpr hD)
  exact (equalRateDeficit_strictAntiOn hk hL D₀).mono (Ici_subset_Ici.mpr hNonpos)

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
  let D : ℝ → ℝ := fun t => 1 - 1 / 4 * (Real.exp (-t) * (Real.sin t + Real.cos t))
  let r : ℝ → ℝ := fun t => Real.exp (-t) * (1 - 1 / 2 * Real.sin t) / D t
  have hD (t : ℝ) : HasDerivAt D (1 / 2 * (Real.exp (-t) * Real.sin t)) t := by
    have hExp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
      ((hasDerivAt_id' t).fun_neg).exp
    have hTrig : HasDerivAt (fun s : ℝ => Real.sin s + Real.cos s)
        (Real.cos t + -Real.sin t) t :=
      (Real.hasDerivAt_sin t).fun_add (Real.hasDerivAt_cos t)
    exact (((hExp.fun_mul hTrig).const_mul (1 / 4)).const_sub 1).congr_deriv (by ring)
  have hDcont : Continuous D := continuous_iff_continuousAt.2 fun t => (hD t).continuousAt
  have hDpos (t : ℝ) (ht : 0 ≤ t) : 0 < D t := by
    have he0 := Real.exp_pos (-t)
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hs := Real.sin_le_one t
    have hc := Real.cos_le_one t
    have hBound : Real.exp (-t) * (Real.sin t + Real.cos t) ≤ Real.exp (-t) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) he0.le
    change 0 < 1 - 1 / 4 * (Real.exp (-t) * (Real.sin t + Real.cos t))
    linarith
  refine ⟨r, D, ?_, ?_, ?_, ?_, ?_⟩
  · have hNum : Continuous (fun t : ℝ => Real.exp (-t) * (1 - 1 / 2 * Real.sin t)) := by fun_prop
    exact hNum.continuousOn.div hDcont.continuousOn (fun t ht => (hDpos t ht).ne')
  · intro t ht
    have hs := Real.sin_le_one t
    exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (hDpos t ht)
  · change 1 - 1 / 4 * (Real.exp (-0) * (Real.sin 0 + Real.cos 0)) = 3 / 4
    simp only [neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
    norm_num
  · intro t ht
    have hCancel : r t * D t = Real.exp (-t) * (1 - 1 / 2 * Real.sin t) :=
      div_mul_cancel₀ _ (hDpos t ht).ne'
    refine (hD t).congr_deriv ?_
    rw [hCancel, one_mul, one_mul, one_mul]
    ring
  · intro n
    constructor
    · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hDcont.continuousOn ?_
      intro t ht
      rw [interior_Icc] at ht
      have hSin : 0 < Real.sin t := by
        rw [← Real.sin_sub_nat_mul_two_pi t n]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      rw [(hD t).deriv]
      have := Real.exp_pos (-t)
      positivity
    · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hDcont.continuousOn ?_
      intro t ht
      rw [interior_Icc] at ht
      have hShift : 0 < Real.sin (t - Real.pi) := by
        rw [← Real.sin_sub_nat_mul_two_pi (t - Real.pi) n]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at hShift
      have hExp := Real.exp_pos (-t)
      rw [(hD t).deriv]
      have hNeg : Real.exp (-t) * Real.sin t < 0 := mul_neg_of_pos_of_neg hExp (by linarith)
      linarith

end Coelestis.Environmental
