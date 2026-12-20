import Coelestis.ClassicalMechanics.DampedOscillatorDecayRate

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Known answer, critical damping `m = k = 1`, `γ = 2`: the slowest rate is `1 = √(k/m)`. -/
example : dampedSlowRate 1 2 1 = 1 := by
  norm_num [dampedSlowRate]

/-- Known answer, overdamped `m = 1`, `γ = 5`, `k = 4` (roots `-1`, `-4`): the slowest rate
is `1`. -/
example : dampedSlowRate 1 5 4 = 1 := by
  unfold dampedSlowRate
  rw [show (5 : ℝ) ^ 2 - 4 * 1 * 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Known answer, underdamped `m = 1`, `γ = 2`, `k = 5`: rate `1` and frequency `2`. -/
example : dampedSlowRate 1 2 5 = 1 ∧ dampedFreq 1 2 5 = 2 := by
  refine ⟨by rw [damped_slowRate_underdamped (by norm_num)]; norm_num, ?_⟩
  unfold dampedFreq
  rw [show (4 : ℝ) * 1 * 5 - 2 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Witness: at `m = k = 1` critical damping is `γ = 2`, and the optimality equality holds. -/
example : dampedSlowRate 1 2 1 = Real.sqrt (1 / 1) :=
  (damped_slowRate_le_critical one_pos one_pos (by norm_num)).2.mpr
    (by rw [mul_one, Real.sqrt_one, mul_one])

/-- Witness: the overdamped hypotheses hold together at `m = 1`, `γ = 5`, `k = 4`, and both
characteristic roots `-1` and `-4` lie at or below `-σ`. -/
example : 0 < dampedSlowRate 1 5 4 ∧ (-1 : ℝ) ≤ -dampedSlowRate 1 5 4 ∧
    (-4 : ℝ) ≤ -dampedSlowRate 1 5 4 :=
  ⟨(damped_slowRate_overdamped one_pos (by norm_num) (by norm_num) (by norm_num)).1,
    damped_real_root_le_neg_slowRate one_pos (by norm_num),
    damped_real_root_le_neg_slowRate one_pos (by norm_num)⟩

/-- Witness: the underdamped solution family at `m = 1`, `γ = 2`, `k = 5`, `A = 1`, `B = 0`. -/
example (t : ℝ) :
    |Real.exp (-dampedSlowRate 1 2 5 * t)
        * (1 * Real.cos (dampedFreq 1 2 5 * t) + 0 * Real.sin (dampedFreq 1 2 5 * t))|
      ≤ (|(1 : ℝ)| + |(0 : ℝ)|) * Real.exp (-dampedSlowRate 1 2 5 * t) :=
  (damped_underdamped_solution one_pos (by norm_num) 1 0).2 t

/-- Witness: the slow and secular modes at critical damping `m = k = 1`, `γ = 2`. -/
example (t : ℝ) :
    1 * deriv (deriv (fun s => s * Real.exp (-dampedSlowRate 1 2 1 * s))) t
      + 2 * deriv (fun s => s * Real.exp (-dampedSlowRate 1 2 1 * s)) t
      + 1 * (t * Real.exp (-dampedSlowRate 1 2 1 * t)) = 0 :=
  damped_critical_secular_mode one_pos (by norm_num) (by norm_num) t

end Coelestis.ClassicalMechanics
