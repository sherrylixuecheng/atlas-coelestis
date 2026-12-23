import Coelestis.ClassicalMechanics.KAMQuadraticRecurrence

/-! CM-14 witness using an exact repeated-squaring iteration with growth factor one. -/

set_option autoImplicit false
namespace Coelestis.ClassicalMechanics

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

open Coelestis.ClassicalMechanics

-- Growth factors C = B = 2 (not one): e n = (1/8)^(2^n) obeys the quadratic step with
-- q = 1/2, and corrections d n = 3 e n (D = 3) are summable.
private theorem eighth_step (n : ℕ) :
    (1 / 8 : ℝ) ^ (2 ^ (n + 1) : ℕ) ≤ 2 * 2 ^ n * ((1 / 8 : ℝ) ^ (2 ^ n : ℕ)) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 2 * 2 ^ n := by
    have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)
    linarith
  have hsq : (1 / 8 : ℝ) ^ (2 ^ (n + 1) : ℕ) = ((1 / 8 : ℝ) ^ (2 ^ n : ℕ)) ^ 2 := by
    rw [← pow_mul, pow_succ]
  rw [hsq]
  have h0 : 0 ≤ ((1 / 8 : ℝ) ^ (2 ^ n : ℕ)) ^ 2 := by positivity
  nlinarith

example (n : ℕ) : 2 * 2 ^ (n + 1) * (1 / 8 : ℝ) ^ (2 ^ n : ℕ) ≤ (1 / 2 : ℝ) ^ (2 ^ n : ℕ) :=
  kam_quadratic_majorant (fun n => (1 / 8 : ℝ) ^ (2 ^ n : ℕ)) 2 2 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (fun n => by positivity) (by norm_num)
    eighth_step n

example : Summable (fun n : ℕ => |3 * (1 / 8 : ℝ) ^ (2 ^ n : ℕ)|) := by
  apply kam_summable_newton_corrections (fun n => (1 / 8 : ℝ) ^ (2 ^ n : ℕ)) _ 2 2 (1 / 2) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n => by positivity) (by norm_num) eighth_step
  intro n
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ (1 / 8 : ℝ) ^ (2 ^ n : ℕ) := by positivity
  rw [abs_of_nonneg (by positivity)]
  nlinarith
