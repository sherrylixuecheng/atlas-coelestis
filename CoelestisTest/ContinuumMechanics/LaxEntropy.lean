import Coelestis.ContinuumMechanics.LaxEntropy

/-!
# Tests for FL-16 · Lax entropy condition

Inviscid Burgers equation `u_t + (u²/2)_x = 0`, whose flux is strictly convex with `f′(u) = u`.

1. **The hypotheses can hold together** (the statements are not vacuous): the Burgers flux is
   strictly convex and `C¹`, and the step from `1` down to `0` moving at speed `1/2` is a weak
   solution with distinct one-sided values.
2. **Known answer**: a Burgers shock between constant states `a ≠ b` (speed `(a + b)/2`) satisfies
   Lax's condition `b < (a + b)/2 < a` iff it jumps down, `b < a`. Concretely the step `1 → 0` is
   admissible and the step `0 → 1` is not.
-/

namespace Coelestis.ContinuumMechanics.LaxTest

open Function Set

/-- The Burgers flux `f(u) = u²/2`. -/
noncomputable def burgers (u : ℝ) : ℝ := u ^ 2 / 2

theorem burgers_contDiff : ContDiff ℝ 1 burgers := by
  unfold burgers; fun_prop

theorem burgers_strictConvex : StrictConvexOn ℝ univ burgers := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hsq : 0 < (x - y) ^ 2 := by positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [burgers, smul_eq_mul]
  nlinarith [mul_pos (mul_pos ha hb) hsq]

theorem burgers_deriv (u : ℝ) : deriv burgers u = u := by
  have : HasDerivAt burgers u u := by
    show HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u
    simpa using (hasDerivAt_pow 2 u).div_const 2
  exact this.deriv

/-- The constant state `c` on the whole plane. -/
def const2 (c : ℝ) : ℝ → ℝ → ℝ := fun _ _ => c

theorem const2_contDiff (c : ℝ) : ContDiff ℝ 1 (uncurry (const2 c)) := contDiff_const

theorem const2_pde (c : ℝ) (t x : ℝ) :
    deriv (fun τ => const2 c τ x) t + deriv (fun y => burgers (const2 c t y)) x = 0 := by
  simp [const2]

/-- The Burgers shock between constant states `a`, `b` at speed `(a + b)/2` is a weak solution. -/
theorem burgers_shock_weak (a b : ℝ) :
    IsWeakSolution burgers (shockProfile ((a + b) / 2) (const2 a) (const2 b)) := by
  rw [rankine_hugoniot burgers _ (const2 a) (const2 b) burgers_contDiff (const2_contDiff a)
    (const2_contDiff b) (fun t x _ => const2_pde a t x) (fun t x _ => const2_pde b t x)]
  intro t
  simp only [const2, burgers]
  ring

/-- Test 1: all hypotheses of `lax_entropy_shock` hold together for the step `1 → 0`. -/
example : StrictConvexOn ℝ univ burgers ∧ ContDiff ℝ 1 burgers ∧
    IsWeakSolution burgers (shockProfile ((1 + 0) / 2) (const2 1) (const2 0)) ∧
    const2 1 0 ((1 + 0) / 2 * 0) ≠ const2 0 0 ((1 + 0) / 2 * 0) :=
  ⟨burgers_strictConvex, burgers_contDiff, burgers_shock_weak 1 0, by simp [const2]⟩

/-- Test 2a: a Burgers shock `a → b` (`a ≠ b`) is Lax-admissible iff it jumps down. -/
theorem burgers_lax_iff (a b : ℝ) (hab : a ≠ b) :
    (b < (a + b) / 2 ∧ (a + b) / 2 < a) ↔ b < a := by
  have h := lax_entropy_shock burgers burgers_strictConvex ((a + b) / 2) (const2 a) (const2 b)
    burgers_contDiff (const2_contDiff a) (const2_contDiff b) (fun t x _ => const2_pde a t x)
    (fun t x _ => const2_pde b t x) (burgers_shock_weak a b) 0 (by simpa [const2] using hab)
  simpa [const2, burgers_deriv] using h

/-- Test 2b: the speed recovered by FL-16.1 is the Burgers average `(a + b)/2`. -/
example (a b : ℝ) (hab : a ≠ b) :
    (a + b) / 2 = (burgers b - burgers a) / (b - a) := by
  have h := shock_speed_eq_slope burgers ((a + b) / 2) (const2 a) (const2 b) burgers_contDiff
    (const2_contDiff a) (const2_contDiff b) (fun t x _ => const2_pde a t x)
    (fun t x _ => const2_pde b t x) (burgers_shock_weak a b) 0 (by simpa [const2] using hab)
  simpa [const2] using h

/-- Test 2c: the downward step `1 → 0` satisfies Lax's condition `0 < 1/2 < 1`. -/
example : (0 : ℝ) < (1 + 0) / 2 ∧ (1 + 0) / 2 < (1 : ℝ) :=
  (burgers_lax_iff 1 0 one_ne_zero).2 (by norm_num)

/-- Test 2d: the upward step `0 → 1` violates it. -/
example : ¬ ((1 : ℝ) < (0 + 1) / 2 ∧ (0 + 1) / 2 < (0 : ℝ)) := by
  rw [burgers_lax_iff 0 1 zero_ne_one]
  norm_num

end Coelestis.ContinuumMechanics.LaxTest
