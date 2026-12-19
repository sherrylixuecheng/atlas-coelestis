import Coelestis.ClassicalMechanics.KAMQuadraticRecurrence

/-! CM-14 witness using an exact repeated-squaring iteration with growth factor one. -/

set_option autoImplicit false
namespace Coelestis.ClassicalMechanics

example : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (2 ^ n : ℕ) := by
  intro n
  positivity

example (n : ℕ) :
    (1 / 2 : ℝ) ^ (2 ^ (n + 1) : ℕ) = ((1 / 2 : ℝ) ^ (2 ^ n : ℕ)) ^ 2 := by
  rw [← pow_mul, pow_succ]

example : (1 / 2 : ℝ) ^ (2 ^ (3 : ℕ) : ℕ) = 1 / 256 := by norm_num

example : Summable (fun n : ℕ => |(1 / 2 : ℝ) ^ (2 ^ n : ℕ)|) := by
  let e : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (2 ^ n : ℕ)
  apply kam_summable_newton_corrections e e 1 1 (1 / 2) 1
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_le_one
  · intro n
    dsimp [e]
    positivity
  · norm_num [e]
  · intro n
    simp [e, pow_succ (2 : ℕ) n, pow_mul]
  · intro n
    have h : 0 ≤ e n := by dsimp [e]; positivity
    simp [abs_of_nonneg h]

end Coelestis.ClassicalMechanics
