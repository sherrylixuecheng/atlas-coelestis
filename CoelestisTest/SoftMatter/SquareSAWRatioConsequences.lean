import Coelestis.SoftMatter.SquareSAWRatioConsequences

/-!
# Tests for PS-04 · Ratio consequences of scaling

1. Nonvacuity: `a_n = 2ⁿ` satisfies the general hypotheses with exponent `0`.
2. The insufficiency statement at `μ = 2`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter.Test

/-- Test 1: the ratio theorem applied to an explicit sequence. -/
example : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 1) / 2 ^ n) Filter.atTop (nhds 2) := by
  apply ratio_tendsto_of_scaling (a := fun n => (2 : ℝ) ^ n) (A := 1) (α := 0) one_ne_zero
    two_ne_zero
  have hEq : (fun n : ℕ => (2 : ℝ) ^ n / (2 ^ n * (n : ℝ) ^ (0 : ℝ))) = fun _ => 1 := by
    funext n
    rw [Real.rpow_zero, mul_one, div_self (pow_ne_zero n two_ne_zero)]
  rw [hEq]
  exact tendsto_const_nhds

/-- Test 2: the ratio limit does not produce the exponent `11/32`. -/
example : ¬ ∃ A : ℝ, 0 < A ∧ Filter.Tendsto
    (fun n : ℕ => (2 : ℝ) ^ n / (2 ^ n * (n : ℝ) ^ ((11 : ℝ) / 32))) Filter.atTop (nhds A) :=
  (ratio_limit_not_sufficient one_lt_two).2

end Coelestis.SoftMatter.Test
