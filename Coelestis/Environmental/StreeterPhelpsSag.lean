import Englib.Environmental.River
import Mathlib.Tactic

/-!
# The Streeter–Phelps sag maximum: critical time and critical deficit (EG-05 extension)

Theory. A river reach downstream of a single discharge, with first-order BOD decay at rate
`k > 0`, reaeration at rate `r > 0`, `r ≠ k`, ultimate BOD `L > 0` and initial oxygen deficit
`D₀ ≥ 0`. The deficit is the imported Englib Streeter–Phelps solution
`Englib.River.deficit k r L D₀ t = k L/(r − k) (e^{−kt} − e^{−rt}) + D₀ e^{−rt}`, which satisfies
`dD/dt = k L e^{−kt} − r D` (`Englib.River.hasDerivAt_deficit`, EG-05.1).

Setting and assumptions. Constant rates, plug flow, `r ≠ k` (the equal-rate case is EG-09).
The hypothesis that produces a sag with an interior maximum is `hInit : r * D₀ < k * L`: the
initial deficit is below `k L / r`, equivalently the deficit is initially increasing
(`D'(0) = k L − r D₀ > 0`). Under it the critical time
`t_c = ln((r/k)(1 − D₀ (r − k)/(k L)))/(r − k)` is well defined (the logarithm's argument is
positive) and positive, for `r > k` and for `r < k` alike.

Main results.
* `streeterPhelpsCriticalTime_pos`: `0 < t_c`.
* `hasDerivAt_deficit_criticalTime`: `dD/dt (t_c) = 0`.
* `deriv_deficit_eq_zero_iff`: `t_c` is the only critical point of `D` on `ℝ`.
* `deficit_strictMonoOn_Iic`, `deficit_strictAntiOn_Ici`: `D` rises up to `t_c` and falls after.
* `deficit_lt_criticalTime`: `t_c` is the unique global maximiser of `D` (on `ℝ`, hence on
  `[0, ∞)` since `t_c > 0`).
* `deficit_criticalTime`: the critical deficit `D(t_c) = (k/r) L e^{−k t_c}`.
* `deficit_strictAntiOn_of_le`: if instead `k L ≤ r D₀`, the deficit decreases strictly on
  `[0, ∞)`, so the maximum is at `t = 0` and there is no sag.

Proof sketch. With `c = r − k`, the oxygen-balance right-hand side factors as
`k² L e^{−rt} (e^{c t_c} − e^{c t})/c`, and also as
`e^{−rt} ((k L − r D₀) + k² L (1 − e^{c t})/c)`. The quotient `(e^{ca} − e^{cb})/c` is positive
exactly when `b < a`, whatever the sign of `c`. Monotonicity then follows from Mathlib's
`strictMonoOn_of_deriv_pos` / `strictAntiOn_of_deriv_neg`.

Not covered: the equal-rate sag maximum (`r = k`), the case `D₀ < 0`, time-varying rates,
distributed sources, dispersion, the inverse problem (allowable load for a given minimum
dissolved oxygen).
-/

set_option autoImplicit false

namespace Coelestis.Environmental

open Set

/-- The Streeter–Phelps critical (travel) time
`t_c = ln((r/k)(1 − D₀ (r − k)/(k L)))/(r − k)`. -/
noncomputable def streeterPhelpsCriticalTime (k r L D₀ : ℝ) : ℝ :=
  Real.log (r / k * (1 - D₀ * (r - k) / (k * L))) / (r - k)

/-- For `c ≠ 0`, `(e^{ca} − e^{cb})/c` is positive when `b < a`. -/
theorem exp_mul_sub_div_pos {c a b : ℝ} (hc : c ≠ 0) (hba : b < a) :
    0 < (Real.exp (c * a) - Real.exp (c * b)) / c := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hba hneg))) hneg
  · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hba hpos))) hpos

/-- For `c ≠ 0`, `(e^{ca} − e^{cb})/c` is negative when `a < b`. -/
theorem exp_mul_sub_div_neg {c a b : ℝ} (hc : c ≠ 0) (hab : a < b) :
    (Real.exp (c * a) - Real.exp (c * b)) / c < 0 := by
  have hpos := exp_mul_sub_div_pos (c := c) hc hab
  have hswap : (Real.exp (c * a) - Real.exp (c * b)) / c =
      -((Real.exp (c * b) - Real.exp (c * a)) / c) := by ring
  rw [hswap]
  linarith

/-- The argument of the logarithm in `t_c` is positive when `r D₀ < k L`. -/
theorem streeterPhelps_logArg_pos {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hInit : r * D₀ < k * L) :
    0 < r / k * (1 - D₀ * (r - k) / (k * L)) := by
  have hkL : 0 < k * L := mul_pos hk hL
  have hlt : D₀ * (r - k) / (k * L) < 1 := by
    rw [div_lt_one hkL]
    nlinarith [mul_nonneg hD₀ hk.le]
  exact mul_pos (div_pos hr hk) (sub_pos.mpr hlt)

/-- `e^{(r − k) t_c}` equals the argument of the logarithm. -/
theorem exp_mul_streeterPhelpsCriticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hL : 0 < L) (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    Real.exp ((r - k) * streeterPhelpsCriticalTime k r L D₀) =
      r / k * (1 - D₀ * (r - k) / (k * L)) := by
  have hsub : r - k ≠ 0 := sub_ne_zero.mpr hrk
  have hcancel : (r - k) * streeterPhelpsCriticalTime k r L D₀ =
      Real.log (r / k * (1 - D₀ * (r - k) / (k * L))) := by
    unfold streeterPhelpsCriticalTime
    exact mul_div_cancel₀ _ hsub
  rw [hcancel, Real.exp_log (streeterPhelps_logArg_pos hk hr hL hD₀ hInit)]

/-- Factorisation of the oxygen-balance rate around the critical time:
`k L e^{−kt} − r D(t) = k² L e^{−rt} (e^{(r−k) t_c} − e^{(r−k) t})/(r − k)`. -/
theorem streeterPhelps_rate_eq {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) (t : ℝ) :
    k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t =
      k ^ 2 * L * Real.exp (-(r * t)) *
        ((Real.exp ((r - k) * streeterPhelpsCriticalTime k r L D₀) -
          Real.exp ((r - k) * t)) / (r - k)) := by
  have hsub : r - k ≠ 0 := sub_ne_zero.mpr hrk
  have hk0 : k ≠ 0 := hk.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hYZ : Real.exp (-(r * t)) * Real.exp ((r - k) * t) = Real.exp (-(k * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [exp_mul_streeterPhelpsCriticalTime hk hr hL hD₀ hrk hInit]
  unfold Englib.River.deficit
  rw [← hYZ]
  field_simp
  ring

/-- Factorisation of the oxygen-balance rate around `t = 0`:
`k L e^{−kt} − r D(t) = e^{−rt} ((k L − r D₀) + k² L (1 − e^{(r−k) t})/(r − k))`. -/
theorem streeterPhelps_rate_eq_initial {k r L D₀ : ℝ} (hrk : r ≠ k) (t : ℝ) :
    k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t =
      Real.exp (-(r * t)) *
        ((k * L - r * D₀) + k ^ 2 * L * ((1 - Real.exp ((r - k) * t)) / (r - k))) := by
  have hsub : r - k ≠ 0 := sub_ne_zero.mpr hrk
  have hYZ : Real.exp (-(r * t)) * Real.exp ((r - k) * t) = Real.exp (-(k * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Englib.River.deficit
  rw [← hYZ]
  field_simp
  ring

/-- Before the critical time the deficit rate is positive. -/
theorem streeterPhelps_rate_pos_of_lt {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) {t : ℝ}
    (ht : t < streeterPhelpsCriticalTime k r L D₀) :
    0 < k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t := by
  rw [streeterPhelps_rate_eq hk hr hL hD₀ hrk hInit]
  have hq := exp_mul_sub_div_pos (sub_ne_zero.mpr hrk) ht
  have hpre : 0 < k ^ 2 * L * Real.exp (-(r * t)) := by positivity
  exact mul_pos hpre hq

/-- After the critical time the deficit rate is negative. -/
theorem streeterPhelps_rate_neg_of_gt {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) {t : ℝ}
    (ht : streeterPhelpsCriticalTime k r L D₀ < t) :
    k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t < 0 := by
  rw [streeterPhelps_rate_eq hk hr hL hD₀ hrk hInit]
  have hq := exp_mul_sub_div_neg (sub_ne_zero.mpr hrk) ht
  have hpre : 0 < k ^ 2 * L * Real.exp (-(r * t)) := by positivity
  exact mul_neg_of_pos_of_neg hpre hq

/-- At the critical time the deficit rate vanishes. -/
theorem streeterPhelps_rate_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    k * (L * Real.exp (-(k * streeterPhelpsCriticalTime k r L D₀))) -
        r * Englib.River.deficit k r L D₀ (streeterPhelpsCriticalTime k r L D₀) = 0 := by
  rw [streeterPhelps_rate_eq hk hr hL hD₀ hrk hInit]
  simp

/-- The critical time is positive exactly under the sag hypothesis `r D₀ < k L`. -/
theorem streeterPhelpsCriticalTime_pos {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    0 < streeterPhelpsCriticalTime k r L D₀ := by
  have hrate0 : k * (L * Real.exp (-(k * 0))) - r * Englib.River.deficit k r L D₀ 0 =
      k * L - r * D₀ := by
    simp [Englib.River.deficit]
  by_contra hle
  push_neg at hle
  rcases hle.lt_or_eq with hlt | heq
  · have hneg := streeterPhelps_rate_neg_of_gt hk hr hL hD₀ hrk hInit hlt
    rw [hrate0] at hneg
    linarith
  · have hzero := streeterPhelps_rate_criticalTime hk hr hL hD₀ hrk hInit
    rw [heq, hrate0] at hzero
    linarith

/-- The derivative of the deficit vanishes at the critical time. -/
theorem hasDerivAt_deficit_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    HasDerivAt (Englib.River.deficit k r L D₀) 0 (streeterPhelpsCriticalTime k r L D₀) :=
  (Englib.River.hasDerivAt_deficit (sub_ne_zero.mpr hrk) L D₀
    (streeterPhelpsCriticalTime k r L D₀)).congr_deriv
    (streeterPhelps_rate_criticalTime hk hr hL hD₀ hrk hInit)

/-- The critical time is the only critical point of the deficit. -/
theorem deriv_deficit_eq_zero_iff {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) (t : ℝ) :
    deriv (Englib.River.deficit k r L D₀) t = 0 ↔ t = streeterPhelpsCriticalTime k r L D₀ := by
  rw [(Englib.River.hasDerivAt_deficit (sub_ne_zero.mpr hrk) L D₀ t).deriv]
  constructor
  · intro hzero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := streeterPhelps_rate_pos_of_lt hk hr hL hD₀ hrk hInit hlt
      linarith
    · have := streeterPhelps_rate_neg_of_gt hk hr hL hD₀ hrk hInit hgt
      linarith
  · rintro rfl
    exact streeterPhelps_rate_criticalTime hk hr hL hD₀ hrk hInit

/-- The deficit is continuous. -/
theorem continuous_deficit {k r : ℝ} (hrk : r ≠ k) (L D₀ : ℝ) :
    Continuous (Englib.River.deficit k r L D₀) :=
  continuous_iff_continuousAt.2 fun t =>
    (Englib.River.hasDerivAt_deficit (sub_ne_zero.mpr hrk) L D₀ t).continuousAt

/-- The deficit increases strictly up to the critical time. -/
theorem deficit_strictMonoOn_Iic {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    StrictMonoOn (Englib.River.deficit k r L D₀) (Iic (streeterPhelpsCriticalTime k r L D₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_deficit hrk L D₀).continuousOn ?_
  intro t ht
  rw [interior_Iic] at ht
  rw [(Englib.River.hasDerivAt_deficit (sub_ne_zero.mpr hrk) L D₀ t).deriv]
  exact streeterPhelps_rate_pos_of_lt hk hr hL hD₀ hrk hInit ht

/-- The deficit decreases strictly after the critical time. -/
theorem deficit_strictAntiOn_Ici {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    StrictAntiOn (Englib.River.deficit k r L D₀) (Ici (streeterPhelpsCriticalTime k r L D₀)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_deficit hrk L D₀).continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(Englib.River.hasDerivAt_deficit (sub_ne_zero.mpr hrk) L D₀ t).deriv]
  exact streeterPhelps_rate_neg_of_gt hk hr hL hD₀ hrk hInit ht

/-- The critical time is the unique global maximiser of the deficit. -/
theorem deficit_lt_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) {t : ℝ}
    (hne : t ≠ streeterPhelpsCriticalTime k r L D₀) :
    Englib.River.deficit k r L D₀ t <
      Englib.River.deficit k r L D₀ (streeterPhelpsCriticalTime k r L D₀) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact deficit_strictMonoOn_Iic hk hr hL hD₀ hrk hInit (mem_Iic.mpr hlt.le) self_mem_Iic hlt
  · exact deficit_strictAntiOn_Ici hk hr hL hD₀ hrk hInit self_mem_Ici (mem_Ici.mpr hgt.le) hgt

/-- The critical deficit: `D(t_c) = (k/r) L e^{−k t_c}`. -/
theorem deficit_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    Englib.River.deficit k r L D₀ (streeterPhelpsCriticalTime k r L D₀) =
      k / r * L * Real.exp (-(k * streeterPhelpsCriticalTime k r L D₀)) := by
  have hzero := streeterPhelps_rate_criticalTime hk hr hL hD₀ hrk hInit
  set tc := streeterPhelpsCriticalTime k r L D₀
  set Dc := Englib.River.deficit k r L D₀ tc
  have hrD : r * Dc = k * (L * Real.exp (-(k * tc))) := by linarith
  calc Dc = r⁻¹ * (r * Dc) := (inv_mul_cancel_left₀ hr.ne' Dc).symm
    _ = r⁻¹ * (k * (L * Real.exp (-(k * tc)))) := by rw [hrD]
    _ = k / r * L * Real.exp (-(k * tc)) := by ring

/-- Without a sag: if `k L ≤ r D₀` the deficit decreases strictly on `[0, ∞)`. -/
theorem deficit_strictAntiOn_of_le {k r L D₀ : ℝ} (hk : 0 < k) (hL : 0 < L) (hrk : r ≠ k)
    (hNoSag : k * L ≤ r * D₀) :
    StrictAntiOn (Englib.River.deficit k r L D₀) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_deficit hrk L D₀).continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  have htpos : 0 < t := ht
  rw [(Englib.River.hasDerivAt_deficit (sub_ne_zero.mpr hrk) L D₀ t).deriv,
    streeterPhelps_rate_eq_initial hrk t]
  have hq0 := exp_mul_sub_div_neg (sub_ne_zero.mpr hrk) htpos
  rw [mul_zero, Real.exp_zero] at hq0
  have hterm : k ^ 2 * L * ((1 - Real.exp ((r - k) * t)) / (r - k)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hq0
  have hsum : (k * L - r * D₀) + k ^ 2 * L * ((1 - Real.exp ((r - k) * t)) / (r - k)) < 0 := by
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsum

end Coelestis.Environmental
