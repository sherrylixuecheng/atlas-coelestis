import Coelestis.SoftMatter.PercusYevickThirdCoefficient

/-!
# Tests for PS-35 · Third Percus–Yevick coefficient

1. Known answer: the exact quotient at `η = 1/2`.
2. The forced coefficient excludes the literature value.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter.Test

/-- Test 1: `(1 + 2η)²/(1 - η)⁴ = 64` at `η = 1/2`. -/
example : (1 + 2 * (1 / 2 : ℝ)) ^ 2 / (1 - 1 / 2) ^ 4 = 64 := by norm_num

/-- Test 2: a compressibility with the literature cubic coefficient is not the closure value. -/
example : 256 * hardSphereFourthVirialRatio ≠ 76 := hardSphere_cubic_coefficient_lt.ne

/-- Test 2: the Percus–Yevick form itself satisfies the hypotheses of the uniqueness theorem. -/
example : (76 : ℝ) = 76 :=
  percusYevick_forces_cubic_coefficient percusYevick_cubic_coefficient
    (Filter.Eventually.of_forall fun _ => rfl)

end Coelestis.SoftMatter.Test
