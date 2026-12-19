import Englib.Environmental.River
import Mathlib.Tactic

/-!
# The Streeter–Phelps sag maximum: critical time and critical deficit (EG-05 extension)

Theory. A river reach downstream of a single discharge, with first-order BOD decay at rate
`k > 0`, reaeration at rate `r > 0`, `r ≠ k`, ultimate BOD `L > 0` and initial oxygen deficit
`D₀ ≥ 0`. The deficit is the imported Englib Streeter–Phelps solution
`Englib.River.deficit k r L D₀ t = k L/(r − k) (e^{−kt} − e^{−rt}) + D₀ e^{−rt}`, which satisfies
`dD/dt = k L e^{−kt} − r D` (`Englib.River.hasDerivAt_deficit`, EG-05.1).

Setting and assumptions. Constant rates, plug flow, `r ≠ k` (the equal-rate case is EG-11).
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
  sorry

/-- For `c ≠ 0`, `(e^{ca} − e^{cb})/c` is negative when `a < b`. -/
theorem exp_mul_sub_div_neg {c a b : ℝ} (hc : c ≠ 0) (hab : a < b) :
    (Real.exp (c * a) - Real.exp (c * b)) / c < 0 := by
  sorry

/-- The argument of the logarithm in `t_c` is positive when `r D₀ < k L`. -/
theorem streeterPhelps_logArg_pos {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hInit : r * D₀ < k * L) :
    0 < r / k * (1 - D₀ * (r - k) / (k * L)) := by
  sorry

/-- `e^{(r − k) t_c}` equals the argument of the logarithm. -/
theorem exp_mul_streeterPhelpsCriticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hL : 0 < L) (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    Real.exp ((r - k) * streeterPhelpsCriticalTime k r L D₀) =
      r / k * (1 - D₀ * (r - k) / (k * L)) := by
  sorry

/-- Factorisation of the oxygen-balance rate around the critical time:
`k L e^{−kt} − r D(t) = k² L e^{−rt} (e^{(r−k) t_c} − e^{(r−k) t})/(r − k)`. -/
theorem streeterPhelps_rate_eq {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) (t : ℝ) :
    k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t =
      k ^ 2 * L * Real.exp (-(r * t)) *
        ((Real.exp ((r - k) * streeterPhelpsCriticalTime k r L D₀) -
          Real.exp ((r - k) * t)) / (r - k)) := by
  sorry

/-- Factorisation of the oxygen-balance rate around `t = 0`:
`k L e^{−kt} − r D(t) = e^{−rt} ((k L − r D₀) + k² L (1 − e^{(r−k) t})/(r − k))`. -/
theorem streeterPhelps_rate_eq_initial {k r L D₀ : ℝ} (hrk : r ≠ k) (t : ℝ) :
    k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t =
      Real.exp (-(r * t)) *
        ((k * L - r * D₀) + k ^ 2 * L * ((1 - Real.exp ((r - k) * t)) / (r - k))) := by
  sorry

/-- Before the critical time the deficit rate is positive. -/
theorem streeterPhelps_rate_pos_of_lt {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) {t : ℝ}
    (ht : t < streeterPhelpsCriticalTime k r L D₀) :
    0 < k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t := by
  sorry

/-- After the critical time the deficit rate is negative. -/
theorem streeterPhelps_rate_neg_of_gt {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) {t : ℝ}
    (ht : streeterPhelpsCriticalTime k r L D₀ < t) :
    k * (L * Real.exp (-(k * t))) - r * Englib.River.deficit k r L D₀ t < 0 := by
  sorry

/-- At the critical time the deficit rate vanishes. -/
theorem streeterPhelps_rate_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    k * (L * Real.exp (-(k * streeterPhelpsCriticalTime k r L D₀))) -
        r * Englib.River.deficit k r L D₀ (streeterPhelpsCriticalTime k r L D₀) = 0 := by
  sorry

/-- The critical time is positive exactly under the sag hypothesis `r D₀ < k L`. -/
theorem streeterPhelpsCriticalTime_pos {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    0 < streeterPhelpsCriticalTime k r L D₀ := by
  sorry

/-- The derivative of the deficit vanishes at the critical time. -/
theorem hasDerivAt_deficit_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    HasDerivAt (Englib.River.deficit k r L D₀) 0 (streeterPhelpsCriticalTime k r L D₀) := by
  sorry

/-- The critical time is the only critical point of the deficit. -/
theorem deriv_deficit_eq_zero_iff {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) (t : ℝ) :
    deriv (Englib.River.deficit k r L D₀) t = 0 ↔ t = streeterPhelpsCriticalTime k r L D₀ := by
  sorry

/-- The deficit is continuous. -/
theorem continuous_deficit {k r : ℝ} (hrk : r ≠ k) (L D₀ : ℝ) :
    Continuous (Englib.River.deficit k r L D₀) := by
  sorry

/-- The deficit increases strictly up to the critical time. -/
theorem deficit_strictMonoOn_Iic {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    StrictMonoOn (Englib.River.deficit k r L D₀) (Iic (streeterPhelpsCriticalTime k r L D₀)) := by
  sorry

/-- The deficit decreases strictly after the critical time. -/
theorem deficit_strictAntiOn_Ici {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    StrictAntiOn (Englib.River.deficit k r L D₀) (Ici (streeterPhelpsCriticalTime k r L D₀)) := by
  sorry

/-- The critical time is the unique global maximiser of the deficit. -/
theorem deficit_lt_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) {t : ℝ}
    (hne : t ≠ streeterPhelpsCriticalTime k r L D₀) :
    Englib.River.deficit k r L D₀ t <
      Englib.River.deficit k r L D₀ (streeterPhelpsCriticalTime k r L D₀) := by
  sorry

/-- The critical deficit: `D(t_c) = (k/r) L e^{−k t_c}`. -/
theorem deficit_criticalTime {k r L D₀ : ℝ} (hk : 0 < k) (hr : 0 < r) (hL : 0 < L)
    (hD₀ : 0 ≤ D₀) (hrk : r ≠ k) (hInit : r * D₀ < k * L) :
    Englib.River.deficit k r L D₀ (streeterPhelpsCriticalTime k r L D₀) =
      k / r * L * Real.exp (-(k * streeterPhelpsCriticalTime k r L D₀)) := by
  sorry

/-- Without a sag: if `k L ≤ r D₀` the deficit decreases strictly on `[0, ∞)`. -/
theorem deficit_strictAntiOn_of_le {k r L D₀ : ℝ} (hk : 0 < k) (hL : 0 < L) (hrk : r ≠ k)
    (hNoSag : k * L ≤ r * D₀) :
    StrictAntiOn (Englib.River.deficit k r L D₀) (Ici 0) := by
  sorry

end Coelestis.Environmental
