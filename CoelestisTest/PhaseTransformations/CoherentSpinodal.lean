import Coelestis.PhaseTransformations.CoherentSpinodal

/-!
# Tests for the coherent spinodal (PT-18, extension of PT-13)

1. **The hypotheses can hold together**: `M = κ = 1`, `η = 1`, `Y = 1` satisfy `0 < M`, `0 < κ`,
   `η ≠ 0`, `0 < Y`; with `f'' = −1` also `−2η²Y = −2 ≤ f'' < 0`, so the gap theorem applies.
2. **Known answer**: for `M = κ = η = Y = 1`, `f'' = −4`,
   `R_coh(k) = −k²(−2 + 2k²)`, so `R_coh(1) = 0`, `R_coh(1/2) = 3/8`, while the chemical rate gives
   `R(1) = 2`, `R(1/2) = 7/8`; the difference at `k = 1/2` is `2Mη²Y k² = 1/2`.
3. **Gap**: at `f'' = −1` the chemical mode `k = 1/2` grows (`R(1/2) = 1/8`) but no coherent mode
   grows; `f'' = −1` lies in the chemical spinodal and not in the coherent one.
-/

namespace Coelestis.PhaseTransformations.Test

/-- Test 1: the hypotheses of the headline theorems hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
    -(2 * (1 : ℝ) ^ 2 * 1) ≤ -1 ∧ (-1 : ℝ) < 0 := by norm_num

/-- Test 2: known values of the coherent and chemical rates. -/
example : coherentGrowthRate 1 (-4) 1 1 1 1 = 0 ∧ coherentGrowthRate 1 (-4) 1 1 1 (1 / 2) = 3 / 8 ∧
    spinodalGrowthRate 1 (-4) 1 1 = 2 ∧ spinodalGrowthRate 1 (-4) 1 (1 / 2) = 7 / 8 := by
  norm_num [coherentGrowthRate, spinodalGrowthRate]

/-- Test 2: the strict comparison at `k = 1/2`, through the theorem. -/
example : coherentGrowthRate 1 (-4) 1 1 1 (1 / 2) < spinodalGrowthRate 1 (-4) 1 (1 / 2) :=
  coherentGrowthRate_lt_spinodalGrowthRate (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Test 2: the coherent criterion at `f'' = −4`: `−4 + 2 < 0`, so a coherent mode grows. -/
example : ∃ k, 0 < coherentGrowthRate 1 (-4) 1 1 1 k :=
  (exists_coherentGrowthRate_pos_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Test 3: at `f'' = −1` a chemical mode grows (`R(1/2) = 1/8`) but no coherent mode grows. -/
example : spinodalGrowthRate 1 (-1) 1 (1 / 2) = 1 / 8 ∧
    ¬ ∃ k, 0 < coherentGrowthRate 1 (-1) 1 1 1 k := by
  refine ⟨by norm_num [spinodalGrowthRate], ?_⟩
  rw [exists_coherentGrowthRate_pos_iff (by norm_num) (by norm_num)]
  norm_num

/-- Test 3: `f'' = −1` separates the two regions for `η = Y = 1`. -/
example : (-1 : ℝ) ∈ {f2 : ℝ | f2 < 0} ∧ (-1 : ℝ) ∉ {f2 : ℝ | f2 + 2 * (1 : ℝ) ^ 2 * 1 < 0} := by
  norm_num [Set.mem_setOf_eq]

end Coelestis.PhaseTransformations.Test
