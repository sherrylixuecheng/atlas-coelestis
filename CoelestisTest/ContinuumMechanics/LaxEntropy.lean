import Coelestis.ContinuumMechanics.LaxEntropy

/-!
# Tests for FL-16 · Lax entropy condition

Inviscid Burgers equation `u_t + (u²/2)_x = 0`, whose flux is strictly convex with `f′(u) = u`.

1. The downward step from `1` to `0` is a weak solution at speed `1/2`; the secant-slope
   formula recovers the same speed.
2. **Known answer**: a Burgers shock between constant states `a ≠ b` (speed `(a + b)/2`) satisfies
   Lax's condition `b < (a + b)/2 < a` iff it jumps down, `b < a`. Concretely the step `1 → 0` is
   admissible and the step `0 → 1` is not.
-/

namespace Coelestis.ContinuumMechanics.LaxTest

open Function Set

/-- The speed recovered by FL-16.1 for the step `1 → 0` is the Burgers average. -/
example : (1 + 0) / 2 = (burgers 0 - burgers 1) / (0 - 1) := by
  have hWeak := (burgers_shock_speed 1 0 ((1 + 0) / 2) one_ne_zero).2 rfl
  have h := shock_speed_eq_slope burgers ((1 + 0) / 2) (const2 1) (const2 0)
    burgers_contDiff (const2_contDiff 1) (const2_contDiff 0)
    (fun t x _ => const2_pde burgers 1 t x) (fun t x _ => const2_pde burgers 0 t x)
    hWeak 0 (by simpa only [const2] using (one_ne_zero : (1 : ℝ) ≠ 0))
  simpa only [const2] using h

/-- Test 2c: the downward step `1 → 0` satisfies Lax's condition `0 < 1/2 < 1`. -/
example : (0 : ℝ) < (1 + 0) / 2 ∧ (1 + 0) / 2 < (1 : ℝ) :=
  (burgers_lax_iff 1 0 one_ne_zero).2 (by norm_num)

/-- Test 2d: the upward step `0 → 1` violates it. -/
example : ¬ ((1 : ℝ) < (0 + 1) / 2 ∧ (0 + 1) / 2 < (0 : ℝ)) := by
  rw [burgers_lax_iff 0 1 zero_ne_one]
  norm_num

end Coelestis.ContinuumMechanics.LaxTest

namespace LaxTest
open Coelestis.ContinuumMechanics

-- Lax: Burgers step 5 → -1 at speed 2 is admissible; -1 → 5 is not.
example : (-1 : ℝ) < (5 + -1) / 2 ∧ (5 + -1) / 2 < (5 : ℝ) :=
  (burgers_lax_iff 5 (-1) (by norm_num)).2 (by norm_num)

example : ¬ ((5 : ℝ) < (-1 + 5) / 2 ∧ (-1 + 5) / 2 < (-1 : ℝ)) := by
  rw [burgers_lax_iff (-1) 5 (by norm_num)]
  norm_num

end LaxTest
