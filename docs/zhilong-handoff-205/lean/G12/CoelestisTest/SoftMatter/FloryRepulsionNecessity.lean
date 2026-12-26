import Coelestis.SoftMatter.FloryRepulsionNecessity

/-!
# Tests for PS-22 · Flory energy without repulsion

1. Nonvacuity: the ideal chain `b = 0` in three dimensions has no minimizer.
2. Known answers: the exponent is `3/5` for `D = 3` and below `1/2` for `D = 5`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter.Test

/-- Test 1: `a = N = 1`, `b = 0`, `D = 3`. -/
example : ¬ ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 < x →
    1 * R ^ 2 / 1 + 0 * 1 ^ 2 / R ^ (2 + 1) ≤ 1 * x ^ 2 / 1 + 0 * 1 ^ 2 / x ^ (2 + 1) :=
  flory_no_minimizer_of_nonpos 2 one_pos le_rfl one_pos

/-- Test 2: five dimensions. -/
example : (3 : ℝ) / (5 + 2) < 1 / 2 := (flory_exponent_lt_half_iff (by norm_num)).mpr (by norm_num)

/-- Test 2: three dimensions. -/
example : ¬ (3 : ℝ) / (3 + 2) < 1 / 2 := fun h =>
  absurd ((flory_exponent_lt_half_iff (by norm_num)).mp h) (by norm_num)

end Coelestis.SoftMatter.Test
