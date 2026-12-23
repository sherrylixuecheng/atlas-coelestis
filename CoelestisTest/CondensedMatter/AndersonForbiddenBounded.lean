import Coelestis.CondensedMatter.AndersonForbiddenBounded

open Coelestis.CondensedMatter

example (n : ℕ) :
    |(0 : ℝ)| ≤ |(0 : ℝ)| * (1 / 2) ^ n :=
  anderson_forbidden_bounded_decay (fun _ => 0) (fun _ => 0)
    3 (1 / 2) 0 (by norm_num) (by norm_num) (by simp) (by norm_num) (by simp) n

/-- Free chain `V = 0` at `E = 5/2 = r + r⁻¹` with `r = 1/2`: the bounded solution
`u n = 3·(1/2)ⁿ` (bound `M = 3`) obeys the recurrence, and the theorem gives the
barrier `|u n| ≤ 3·(1/2)ⁿ`. -/
example (n : ℕ) : |3 * (1 / 2 : ℝ) ^ n| ≤ |3 * (1 / 2 : ℝ) ^ 0| * (1 / 2) ^ n :=
  anderson_forbidden_bounded_decay (fun _ => 0) (fun k => 3 * (1 / 2 : ℝ) ^ k)
    (5 / 2) (1 / 2) 3 (by norm_num) (by norm_num)
    (fun k => by rw [pow_succ, pow_succ]; ring)
    (fun _ => by norm_num)
    (fun k => by
      rw [abs_of_pos (by positivity)]
      have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
      linarith) n

