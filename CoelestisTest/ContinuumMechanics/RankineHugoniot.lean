import Coelestis.ContinuumMechanics.RankineHugoniot

/-!
# Tests for FL-09 · Rankine–Hugoniot jump condition

Inviscid Burgers equation `u_t + (u²/2)_x = 0` with constant states on either side of the line
`x = s t`.

1. **The hypotheses can hold together** (the statement is not vacuous): constant states are `C¹`
   classical solutions on each side, and the Burgers flux is `C¹`.
2. **Known answer**: for constant states `a ≠ b` the Burgers shock is a weak solution exactly when
   its speed is the average `s = (a + b)/2`. In particular the step from `1` down to `0` moving at
   speed `1/2` is a weak solution, and the same step moving at speed `1` is not.
-/

namespace Coelestis.ContinuumMechanics.Test

open Function

/-- The Burgers flux `f(u) = u²/2`. -/
noncomputable def burgers (u : ℝ) : ℝ := u ^ 2 / 2

theorem burgers_contDiff : ContDiff ℝ 1 burgers := by
  unfold burgers; fun_prop

/-- The constant state `c` on the whole plane. -/
def const2 (c : ℝ) : ℝ → ℝ → ℝ := fun _ _ => c

theorem const2_contDiff (c : ℝ) : ContDiff ℝ 1 (uncurry (const2 c)) := contDiff_const

theorem const2_pde (c : ℝ) (t x : ℝ) :
    deriv (fun τ => const2 c τ x) t + deriv (fun y => burgers (const2 c t y)) x = 0 := by
  simp [const2]

/-- Test 1: every hypothesis of `rankine_hugoniot` holds for constant states and any speed. -/
example (a b s : ℝ) :
    ContDiff ℝ 1 burgers ∧ ContDiff ℝ 1 (uncurry (const2 a)) ∧ ContDiff ℝ 1 (uncurry (const2 b)) ∧
    (∀ t x, x < s * t →
      deriv (fun τ => const2 a τ x) t + deriv (fun y => burgers (const2 a t y)) x = 0) ∧
    (∀ t x, s * t < x →
      deriv (fun τ => const2 b τ x) t + deriv (fun y => burgers (const2 b t y)) x = 0) :=
  ⟨burgers_contDiff, const2_contDiff a, const2_contDiff b, fun t x _ => const2_pde a t x,
    fun t x _ => const2_pde b t x⟩

/-- Test 2a: the Burgers shock speed between constant states `a ≠ b` is `(a + b)/2`. -/
theorem burgers_shock_speed (a b s : ℝ) (hab : a ≠ b) :
    IsWeakSolution burgers (shockProfile s (const2 a) (const2 b)) ↔ s = (a + b) / 2 := by
  rw [rankine_hugoniot burgers s (const2 a) (const2 b) burgers_contDiff (const2_contDiff a)
    (const2_contDiff b) (fun t x _ => const2_pde a t x) (fun t x _ => const2_pde b t x)]
  simp only [const2, burgers]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  constructor
  · intro h
    have h0 := h 0
    apply mul_left_cancel₀ hba
    linear_combination h0
  · intro h t
    rw [h]
    ring

/-- Test 2b: the step from `1` to `0` moving at speed `1/2` is a weak solution of Burgers. -/
example : IsWeakSolution burgers (shockProfile (1 / 2) (const2 1) (const2 0)) :=
  (burgers_shock_speed 1 0 (1 / 2) one_ne_zero).2 (by norm_num)

/-- Test 2c: the same step moving at speed `1` is not. -/
example : ¬ IsWeakSolution burgers (shockProfile 1 (const2 1) (const2 0)) := by
  rw [burgers_shock_speed 1 0 1 one_ne_zero]
  norm_num

end Coelestis.ContinuumMechanics.Test
