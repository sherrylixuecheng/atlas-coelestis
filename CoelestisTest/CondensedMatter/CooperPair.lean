import Coelestis.CondensedMatter.CooperPair

/-!
# Tests for CD-05 · Cooper instability

1. **The hypotheses can hold together**: `N₀ = 1`, `V = 1`, `ħω_D = 1` give a bound pair
   `E < 0` solving the pair equation, and it is the only one.
2. **Known answer for the integral**: `∫₀^1 dξ/(2ξ + 2) = ½ log 2` (that is `E = −2`,
   `(2·1 + 2)/2 = 2`).
3. **Known answer for the energy**: at `N₀V = 2/log 3`, `e^{2/(N₀V)} = 3`, so
   `E = −2ħω_D/(3 − 1) = −ħω_D`; with `ħω_D = 1`, `E = −1`.
4. **Weak attraction still binds**: at `N₀ = 1`, `V = 1/100` (so `N₀V = 0.01`) there is still a
   negative solution.
-/

namespace Coelestis.CondensedMatter.Test

/-- Test 1: the hypotheses hold together, and the bound pair exists and is unique. -/
example : cooperEnergy 1 1 1 < 0 ∧ 1 * 1 * cooperIntegral 1 (cooperEnergy 1 1 1) = 1 :=
  ⟨cooperEnergy_neg one_pos one_pos one_pos, cooper_bound_pair one_pos one_pos one_pos⟩

example : ∃! E : ℝ, E < 0 ∧ 1 * 1 * cooperIntegral 1 E = 1 :=
  cooper_instability one_pos one_pos 1 one_pos

/-- Test 2: `∫₀^1 dξ/(2ξ + 2) = ½ log 2`. -/
example : cooperIntegral 1 (-2) = Real.log 2 / 2 := by
  rw [cooperIntegral_eq zero_le_one (by norm_num)]
  norm_num

/-- Test 3: with `e^{2/(N₀V)} = 3` the pair energy is `−ħω_D`. -/
example : cooperEnergy 1 (2 / Real.log 3) 1 = -1 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold cooperEnergy
  have : 2 / (1 * (2 / Real.log 3)) = Real.log 3 := by field_simp
  rw [this, Real.exp_log (by norm_num)]
  norm_num

/-- Test 4: a weak attraction `N₀V = 1/100` still gives a bound pair. -/
example : ∃ E : ℝ, E < 0 ∧ 1 * (1 / 100) * cooperIntegral 1 E = 1 :=
  (cooper_instability one_pos one_pos (1 / 100) (by norm_num)).exists

end Coelestis.CondensedMatter.Test
