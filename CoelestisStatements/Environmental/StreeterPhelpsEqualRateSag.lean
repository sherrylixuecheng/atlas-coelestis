import Englib.Environmental.River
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

/-- The imported deficit at time zero is the prescribed initial deficit. -/
theorem englib_deficit_initial (k r L D₀ : ℝ) :
    Englib.River.deficit k r L D₀ 0 = D₀ := by
  sorry

/-- The imported formula at `r = k` drops the source term. -/
theorem englib_deficit_equal_rates (k L D₀ t : ℝ) :
    Englib.River.deficit k k L D₀ t = D₀ * Real.exp (-(k * t)) := by
  sorry

/-- The imported formula at `r = k` does not solve the oxygen balance. -/
theorem englib_deficit_equal_rates_not_solution (k L D₀ : ℝ) (hSource : k * L ≠ 0) :
    ¬ HasDerivAt (Englib.River.deficit k k L D₀)
      (k * (L * Real.exp (-(k * 0))) - k * Englib.River.deficit k k L D₀ 0) 0 := by
  sorry

/-- Factorised derivative of the equal-rate deficit. -/
theorem hasDerivAt_equalRateDeficit {k L : ℝ} (hk : k ≠ 0) (hL : L ≠ 0) (D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k ^ 2 * L * Real.exp (-(k * t)) * (equalRateCriticalTime k L D₀ - t)) t := by
  sorry

/-- The equal-rate deficit solves the oxygen balance. -/
theorem equalRateDeficit_balance (k L D₀ t : ℝ) :
    HasDerivAt (equalRateDeficit k L D₀)
      (k * (L * Real.exp (-(k * t))) - k * equalRateDeficit k L D₀ t) t := by
  sorry

/-- The equal-rate critical time is positive exactly when the initial deficit is below `L`. -/
theorem equalRateCriticalTime_pos_iff {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    0 < equalRateCriticalTime k L D₀ ↔ D₀ < L := by
  sorry

/-- The deficit rises up to the critical time. -/
theorem equalRateDeficit_strictMonoOn {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    StrictMonoOn (equalRateDeficit k L D₀) (Iic (equalRateCriticalTime k L D₀)) := by
  sorry

/-- The deficit falls after the critical time. -/
theorem equalRateDeficit_strictAntiOn {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    StrictAntiOn (equalRateDeficit k L D₀) (Ici (equalRateCriticalTime k L D₀)) := by
  sorry

/-- Unique global maximum of the equal-rate deficit, with its value. -/
theorem equalRateDeficit_critical {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (D₀ : ℝ) :
    equalRateDeficit k L D₀ (equalRateCriticalTime k L D₀) =
        L * Real.exp (-(k * equalRateCriticalTime k L D₀)) ∧
      ∀ t, t ≠ equalRateCriticalTime k L D₀ →
        equalRateDeficit k L D₀ t < equalRateDeficit k L D₀ (equalRateCriticalTime k L D₀) := by
  sorry

/-- With initial deficit at least `L` there is no interior sag. -/
theorem equalRateDeficit_no_sag {k L D₀ : ℝ} (hk : 0 < k) (hL : 0 < L) (hD : L ≤ D₀) :
    StrictAntiOn (equalRateDeficit k L D₀) (Ici 0) := by
  sorry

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
  sorry

end Coelestis.Environmental
