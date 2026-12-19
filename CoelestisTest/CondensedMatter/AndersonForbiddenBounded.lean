import Coelestis.CondensedMatter.AndersonForbiddenBounded

open Coelestis.CondensedMatter

example (n : ℕ) :
    |(0 : ℝ)| ≤ |(0 : ℝ)| * (1 / 2) ^ n :=
  anderson_forbidden_bounded_decay (fun _ => 0) (fun _ => 0)
    3 (1 / 2) 0 (by norm_num) (by norm_num) (by simp) (by norm_num) (by simp) n
