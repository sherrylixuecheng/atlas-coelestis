import Coelestis.Nonequilibrium.BrownianMotion

/-!
# Tests for NE-02 · Einstein theory of Brownian motion

1. **The hypotheses can hold together**: `D = 1`, `t = 1` satisfy `0 < D` and `0 < t`, and the
   kernel is then a genuine probability density (positive, mass `1`).
2. **Known answer**: at the origin the kernel equals `1 / √(4 π D t)`.
3. **Known answer**: for `D = 1/2`, `t = 1` the kernel is the standard normal density
   `exp(−x²/2) / √(2π)`, whose variance is `1 = 2 · ½ · 1`.
4. **Known answer**: in three dimensions with `D = 1`, `t = 1` the mean-square displacement is `6`.
-/

namespace Coelestis.Nonequilibrium.Test

open Real

/-- Test 1: the hypotheses hold together and the kernel is then a probability density. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (∀ x, 0 < heatKernel 1 1 x) ∧ ∫ x, heatKernel 1 1 x = 1 :=
  ⟨one_pos, one_pos, heatKernel_pos one_pos one_pos, heatKernel_integral one_pos one_pos⟩

/-- Test 2: the value at the origin is `1 / √(4 π D t)`. -/
example (D t : ℝ) : heatKernel D t 0 = 1 / Real.sqrt (4 * π * D * t) := by
  simp [heatKernel]

/-- Test 3a: for `D = 1/2`, `t = 1` the kernel is the standard normal density. -/
example (x : ℝ) : heatKernel (1 / 2) 1 x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * π) := by
  unfold heatKernel; congr 2 <;> ring

/-- Test 3b: and its second moment is `1`. -/
example : ∫ x, x ^ 2 * heatKernel (1 / 2) 1 x = 1 := by
  rw [heatKernel_msd (by norm_num) one_pos]; norm_num

/-- Test 4: in three dimensions with `D = t = 1`, `⟨r²⟩ = 6`. -/
example : ∫ r, ‖r‖ ^ 2 * heatKernelEuclid 3 1 1 r = 6 := by
  rw [heatKernel3_msd one_pos one_pos]; norm_num

end Coelestis.Nonequilibrium.Test
