import Coelestis.CondensedMatter.AndersonWronskian

open Coelestis.CondensedMatter

example (r : ℕ) :
    andersonWronskian (fun n => (2 : ℝ) ^ n) (fun n => (1 / 2 : ℝ) ^ n) r = -(3 / 2) := by
  have h (a : ℝ) (ha : a ^ 2 = ((5 / 2 : ℝ) - 0) * a - 1) (n : ℕ) :
      a ^ (n + 2) = ((5 / 2 : ℝ) - 0) * a ^ (n + 1) - a ^ n := by
    rw [pow_add a n 2, pow_add a n 1, pow_one, ha]
    ring
  rw [anderson_wronskian_constant (fun _ => 0) (5 / 2) _ _
    (h 2 (by norm_num)) (h (1 / 2) (by norm_num)) r]
  norm_num [andersonWronskian]
