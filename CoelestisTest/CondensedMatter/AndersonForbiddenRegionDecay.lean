import Coelestis.CondensedMatter.AndersonForbiddenRegionDecay

/-! CD-70 tests: the forbidden-region decay bound applied to an explicit decaying solution.

With zero potential and energy `E = r + r⁻¹ = 5/2` at `r = 1/2`, the sequence
`u n = 3 · (1/2)ⁿ` solves the recurrence, the gap condition holds with equality, and the
bound `|u n| ≤ |u 0| rⁿ` is attained. -/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Filter
open scoped Topology

example (n : ℕ) : |(0 : ℝ)| ≤ |(0 : ℝ)| * (1 / 2) ^ n := by simp

example : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The zero site potential. -/
private noncomputable def zeroPotential : ℕ → ℝ := fun _ => 0

/-- The decaying solution `u n = 3 · (1/2)ⁿ`. -/
private noncomputable def decayU (n : ℕ) : ℝ := 3 * (1 / 2) ^ n

private lemma decayU_rec (n : ℕ) :
    decayU (n + 2) + decayU n = (5 / 2 - zeroPotential (n + 1)) * decayU (n + 1) := by
  simp only [decayU, zeroPotential]
  ring

private lemma decayU_gap (n : ℕ) : (1 / 2 : ℝ) + (1 / 2)⁻¹ ≤ |5 / 2 - zeroPotential (n + 1)| := by
  simp only [zeroPotential, sub_zero]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  norm_num

private lemma decayU_tendsto : Tendsto decayU atTop (𝓝 0) := by
  have hLimit := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3
  rw [mul_zero] at hLimit
  exact hLimit

/-- Known answer: the boundary value is 3 and the fourth site carries `3/16`. -/
example : decayU 0 = 3 ∧ decayU 4 = 3 / 16 := by
  constructor <;> norm_num [decayU]

/-- Non-vacuity witness: all hypotheses of `anderson_forbidden_region_exp_decay` hold for the
explicit solution, and the bound at site 4 is the exact value `3/16 ≤ 3 · (1/2)⁴`. -/
example : |decayU 4| ≤ |decayU 0| * (1 / 2) ^ 4 :=
  anderson_forbidden_region_exp_decay zeroPotential decayU (5 / 2) (1 / 2) (by norm_num)
    (by norm_num) decayU_rec decayU_gap decayU_tendsto 4

/-- The bound is sharp on this solution: equality holds at every site. -/
example (n : ℕ) : |decayU n| = |decayU 0| * (1 / 2) ^ n := by
  simp only [decayU, pow_zero, mul_one]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 3 * (1 / 2) ^ n),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]

end Coelestis.CondensedMatter
