import Coelestis.SpecialRelativity.Ignatowsky

/-!
# Tests for SR-09 · Lorentz transformations from the relativity principle

1. **The hypotheses can hold together** (the statements are not vacuous): the Galilean family
   (`K = 0`, all velocities) and the Lorentz family with `c = 1` (`K = 1`, velocities `|v| < 1`)
   both satisfy `IgnatowskyFamily`, so SR-09.1 applies to them.
2. **Known answers**: for `c = 1`, `v = 3/5` the Ignatowsky matrix is `[[5/4, -3/4], [-3/4, 5/4]]`
   (`γ = 5/4`); the Galilean matrix at `v = 2` is `[[1, 0], [-2, 1]]`; with `K = 1` the velocities
   `1/2` and `1/2` compose to `4/5`, and with `K = 0` they compose to `1`.
3. For the Lorentz family the constant found by SR-09.1 is `K = 1`, by SR-09.2.
-/

namespace Coelestis.SpecialRelativity.Test

open Coelestis.SpecialRelativity

/-- Test 1: the Galilean family on all velocities satisfies the hypotheses. -/
private theorem galilean_family :
    IgnatowskyFamily {v : ℝ | 0 * v ^ 2 < 1}
      (fun v => ignatowskyMatrix 0 (1 / Real.sqrt (1 - 0 * v ^ 2)) v) :=
  ignatowskyFamily_of_nonneg le_rfl

/-- Test 1: the Lorentz family (`c = 1`) satisfies the hypotheses. -/
private theorem lorentz_family :
    IgnatowskyFamily {v : ℝ | 1 * v ^ 2 < 1}
      (fun v => ignatowskyMatrix 1 (1 / Real.sqrt (1 - 1 * v ^ 2)) v) :=
  ignatowskyFamily_of_nonneg zero_le_one

/-- Test 1: SR-09.1 applies to the Lorentz family. -/
example : ∃ K : ℝ, ∀ v ∈ {v : ℝ | 1 * v ^ 2 < 1}, 0 < 1 - K * v ^ 2 ∧
    ignatowskyMatrix 1 (1 / Real.sqrt (1 - 1 * v ^ 2)) v =
      ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v :=
  ignatowsky_theorem lorentz_family

/-- Known answer: `√(16/25) = 4/5`, so `γ(3/5) = 5/4` for `c = 1`. -/
private theorem sqrt_sixteen_25 : Real.sqrt (1 - 1 * (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  rw [show (1 - 1 * (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: the `c = 1` boost with `v = 3/5` is `[[5/4, -3/4], [-3/4, 5/4]]`. -/
example : ignatowskyMatrix 1 (1 / Real.sqrt (1 - 1 * (3 / 5 : ℝ) ^ 2)) (3 / 5) =
    !![5 / 4, -3 / 4; -3 / 4, 5 / 4] := by
  rw [sqrt_sixteen_25]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ignatowskyMatrix]

/-- Known answer: the Galilean matrix at `v = 2` is `t' = t`, `x' = x - 2 t`. -/
example : ignatowskyMatrix 0 (1 / Real.sqrt (1 - 0 * (2 : ℝ) ^ 2)) 2 = !![1, 0; -2, 1] :=
  ignatowsky_galilean 2

/-- Known answer: with `K = 1`, `1/2 ⊕ 1/2 = 4/5`. -/
example : ((1 / 2 : ℝ) + 1 / 2) / (1 + 1 * (1 / 2) * (1 / 2)) = 4 / 5 := by norm_num

/-- Known answer: with `K = 0`, `1/2 ⊕ 1/2 = 1` (Galilean addition). -/
example : ((1 / 2 : ℝ) + 1 / 2) / (1 + 0 * (1 / 2) * (1 / 2)) = 1 := by norm_num

/-- Test 3: for the Lorentz family the constant is `K = 1` (seen at `v = 3/5`). -/
example (K : ℝ)
    (hK : ignatowskyMatrix 1 (1 / Real.sqrt (1 - 1 * (3 / 5 : ℝ) ^ 2)) (3 / 5) =
      ignatowskyMatrix K (1 / Real.sqrt (1 - K * (3 / 5 : ℝ) ^ 2)) (3 / 5)) : 1 = K :=
  ignatowsky_K_unique (by rw [sqrt_sixteen_25]; norm_num) (by norm_num) hK

end Coelestis.SpecialRelativity.Test
