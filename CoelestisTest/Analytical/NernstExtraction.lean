import Coelestis.Analytical.NernstExtraction

/-!
# Tests for AN-07 · Nernst distribution law and multi-stage liquid-liquid extraction

1. **The hypotheses can hold together** (the statements are not vacuous): an equal-potential pair
   with `μ°_org = −ln 2`, `μ°_aq = 0`, `R = T = 1`, `c_org = 2`, `c_aq = 1`; and a full two-stage
   extraction with `K_D = 1`, `V_aq = V_org = 1`, starting amount `1`.
2. **Known answer for the distribution constant**: that pair gives `K_D = exp(ln 2) = 2`.
3. **Known answers for extraction** with `x = K_D V_org / V_aq = 1`: one stage leaves `1/2`,
   two stages (half the solvent each) leave `(2/3)² = 4/9`, and `n = 0` leaves everything.
   The two-stage value is reached by solving each stage's mass balance by hand (`2/3`, then
   `4/9`) and agrees with `multiStage_remaining`.
-/

namespace Coelestis.Analytical.Test

open Coelestis.Analytical Real

/-- Test 1a / 2: an equal-potential pair exists, and its distribution constant is `2`. -/
example : (-log 2) + 1 * 1 * log 2 = 0 + 1 * 1 * log 1 ∧
    distributionConstant (-log 2) 0 1 1 = 2 := by
  refine ⟨by simp, ?_⟩
  rw [distributionConstant]; norm_num; exact exp_log (by norm_num)

/-- Test 2 via the theorem: the ratio `2 / 1` equals the distribution constant. -/
example : (2 : ℝ) / 1 = distributionConstant (-log 2) 0 1 1 :=
  nernst_distribution_law (-log 2) 0 1 1 2 1 one_pos one_pos (by norm_num) one_pos (by simp)

/-- Test 3a: with `x = 1`, one stage leaves `1/2`, two stages leave `4/9`, zero stages `1`. -/
example : extractionRemaining 1 1 = 1 / 2 ∧ extractionRemaining 1 2 = 4 / 9 ∧
    extractionRemaining 1 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [extractionRemaining]

/-- Test 3b: one-stage mass balance with `K_D = 1`, `V_aq = V_org = 1`, `m = 1`: `c_aq = 1/2`. -/
example : (1 / 2 : ℝ) * 1 = 1 * (1 / (1 + 1 * 1)) :=
  oneStage_remaining 1 1 1 1 (1 / 2) (1 / 2) zero_le_one one_pos zero_le_one (by norm_num)
    (by norm_num)

/-- The two-stage extraction of test 1b: aqueous amounts `1, 2/3, 4/9`. -/
private noncomputable def amt : ℕ → ℝ := fun k => (2 / 3) ^ k

/-- Test 1b / 3c: the stage hypotheses of `multiStage_remaining` hold together, and the amount
left after two stages is `4/9`, matching `extractionRemaining 1 2`. -/
example : amt 2 = 4 / 9 ∧ amt 2 = amt 0 * extractionRemaining (1 * 1 / 1) 2 := by
  have hstage : amt 2 = amt 0 * extractionRemaining (1 * 1 / 1) 2 := by
    refine multiStage_remaining 1 1 1 2 amt (fun k => amt (k + 1)) (fun k => amt (k + 1))
      two_pos zero_le_one one_pos zero_le_one (fun _ _ => by ring) ?_ (fun _ _ => by ring)
    intro k _
    simp only [amt, pow_succ]; push_cast; ring
  exact ⟨by norm_num [amt], hstage⟩

/-- Test 3d: strict decrease from one to two stages, from the theorem. -/
example : extractionRemaining 1 2 < extractionRemaining 1 1 :=
  extractionRemaining_strictAnti 1 one_pos (by norm_num)

end Coelestis.Analytical.Test
