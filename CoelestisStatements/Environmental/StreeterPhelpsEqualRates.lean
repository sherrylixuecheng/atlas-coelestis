import Englib.Environmental.River
import Mathlib.Tactic

/-!
# Streeter–Phelps initial-value solutions for coincident rates (EG-11)

The oxygen deficit has prescribed first-order loading and linear reaeration, with the load
at time `t` proportional to `exp (-k * t)`. At equal rates the solution is a linear
polynomial times that exponential. At distinct rates the imported Englib solution applies.
The difference of two solutions follows the homogeneous constant-rate equation. This concerns
the constant-coefficient oxygen balance and does not locate the sag maximum.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

/-- For equal rates, the exponential times a linear polynomial solves the initial-value problem. -/
theorem streeter_phelps_equal_rates (k L D₀ : ℝ) :
    let D := fun t => (D₀ + k * L * t) * Real.exp (-(k * t))
    D 0 = D₀ ∧ ∀ t, HasDerivAt D (k * (L * Real.exp (-(k * t))) - k * D t) t := by
  sorry

/-- The oxygen deficit is uniquely determined by its initial value at any pair of constant rates. -/
theorem streeter_phelps_solution_unique (k r L : ℝ) {D E : ℝ → ℝ}
    (h₀ : D 0 = E 0)
    (hD : ∀ t, HasDerivAt D (k * (L * Real.exp (-(k * t))) - r * D t) t)
    (hE : ∀ t, HasDerivAt E (k * (L * Real.exp (-(k * t))) - r * E t) t) : D = E := by
  sorry

end Coelestis.Environmental
