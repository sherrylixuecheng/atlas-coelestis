import Coelestis.Kinetics.SecondOrderRateLaws

/-!
# Tests for the integrated second-order rate laws

1. **Known answer**: with `k = [A]₀ = 1`, `[A](1) = 1/3`, so `1/[A](1) = 3 = 1 + 2·1·1`.
2. **Non-vacuity of `secondOrder_integrated_law`**: the explicit solution with `k = [A]₀ = 1`
   satisfies every hypothesis, and the law gives `1/[A](t) = 1 + 2 t`.
3. **Known answer**: the explicit `A + B` pair starts at `([A]₀, [B]₀) = (1, 2)`.
4. **Non-vacuity of `mixedSecondOrder_integrated_law`**: that explicit pair with `k = 1` stays
   positive for `t ≥ 0`, and the law gives `ln([B] / (2 [A])) = t`.
-/

namespace Coelestis.Kinetics.Test

open Coelestis.Kinetics

/-- Test 1. -/
example : secondOrderConc 1 1 1 = 1 / 3 := by
  norm_num [secondOrderConc]

/-- Test 2. -/
example : ∀ t, 0 ≤ t → (secondOrderConc 1 1 t)⁻¹ = (1 : ℝ)⁻¹ + 2 * 1 * t := by
  have hDen : ∀ t : ℝ, 0 ≤ t → 0 < 1 + 2 * 1 * 1 * t := fun t ht => by linarith
  refine secondOrder_integrated_law (k := 1) (a₀ := 1) ?_ ?_ ?_
  · norm_num [secondOrderConc]
  · intro t ht
    unfold secondOrderConc
    exact div_pos one_pos (hDen t ht)
  · intro t ht
    exact secondOrderConc_hasDerivAt (hDen t ht).ne'

/-- Test 3. -/
example : mixedConcA 1 1 2 0 = 1 ∧ mixedConcB 1 1 2 0 = 2 := by
  constructor <;> norm_num [mixedConcA, mixedConcB]

/-- Test 4. -/
example : ∀ t, 0 ≤ t →
    Real.log (mixedConcB 1 1 2 t * 1 / (mixedConcA 1 1 2 t * 2)) = (2 - 1) * 1 * t := by
  have hDen : ∀ t : ℝ, 0 ≤ t → 0 < 2 * Real.exp ((2 - 1) * 1 * t) - 1 := fun t ht => by
    have := Real.one_le_exp (x := (2 - 1) * 1 * t) (by linarith)
    linarith
  refine mixedSecondOrder_integrated_law (k := 1) (a₀ := 1) (b₀ := 2) ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [mixedConcA]
  · norm_num [mixedConcB]
  · intro t ht
    exact div_pos (by norm_num) (hDen t ht)
  · intro t ht
    exact div_pos (by positivity) (hDen t ht)
  · intro t ht
    exact (mixedConc_hasDerivAt (hDen t ht).ne').1
  · intro t ht
    exact (mixedConc_hasDerivAt (hDen t ht).ne').2

end Coelestis.Kinetics.Test
