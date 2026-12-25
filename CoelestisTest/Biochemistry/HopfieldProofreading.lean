import Coelestis.Biochemistry.HopfieldProofreading

/-!
# Tests for BC-07 · Kinetic proofreading (Hopfield scheme)

* Known answer: a two-proofreading-stage chain (`n = 2`) with unit rates and unit influx,
  solved by hand (`occ j = 2^-(j+1)`), has product flux `1/8`, and the derived flux formula
  reproduces it.
* Known answer: Hopfield's one-step scheme with `kon = c = E = 1`, `koffᴿ = lᴿ = 1`,
  `koffᵂ = lᵂ = 2` (so `f = 1/2`) and `m = w = 1`, solved by hand, has error ratio
  `(1/9)/(1/4) = 4/9`, which the closed form and the bounds `1/4 < 4/9 ≤ 1` reproduce.
* Non-vacuity of the limit theorems: an explicit family with `m = w = 1/(i+1)` satisfies
  every hypothesis of `hopfield_error_ratio_tendsto` and of
  `no_proofreading_error_ratio_tendsto`.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Biochemistry.Test

/-- Hand-solved occupations of a unit-rate chain with two proofreading stages. -/
noncomputable def unitOcc (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

example : (fun _ : ℕ => (1 : ℝ)) 2 * unitOcc 2 = 1 / 8 := by
  have h := proofreading_steady_flux 2 1 1 1 (fun _ => 1) (fun _ => 1) unitOcc
    (fun _ => one_pos) (fun _ => one_pos) (by norm_num [unitOcc])
    (fun j _ => by simp only [unitOcc, pow_succ]; ring)
  rw [h]
  norm_num [Finset.prod_range_succ]

/-- Hopfield's scheme at the hand-solved point: right flux `1/4`. -/
example : (1 : ℝ) * (1 / 4) = 1 * 1 * 1 * 1 * 1 / ((1 + 1) * (1 + 1)) :=
  hopfield_steady_flux 1 1 1 1 1 1 1 (1 / 2) (1 / 4) one_pos one_pos one_pos one_pos
    (by norm_num) (by norm_num)

/-- Hopfield's scheme at the hand-solved point: error ratio `4/9`. -/
example : ((1 : ℝ) * (1 / 9)) / (1 * (1 / 4)) = 4 / 9 := by
  have h := hopfield_error_ratio 1 1 1 1 2 1 1 2 1 (1 / 2) (1 / 4) (1 / 3) (1 / 9)
    one_pos one_pos one_pos one_pos two_pos one_pos one_pos two_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num

/-- Non-vacuity of `proofreading_error_ratio_bounds` (`n = 1`, `f = 1/2`) at the same
hand-solved point; its conclusion there reads `1/4 < 4/9 ≤ 1`. -/
example : (1 / 2 : ℝ) ^ 2 < (1 * (1 / 9)) / (1 * (1 / 4)) ∧
    ((1 : ℝ) * (1 / 9)) / (1 * (1 / 4)) ≤ 1 := by
  have h := proofreading_error_ratio_bounds 1 (1 / 2) 1 1 1 (by norm_num) (by norm_num)
    (fun j => if j = 0 then 1 else 1) (fun j => if j = 0 then 2 else 2) (fun _ => 1)
    (fun j => if j = 0 then 1 / 2 else 1 / 4) (fun j => if j = 0 then 1 / 3 else 1 / 9)
    one_pos one_pos one_pos (fun j => by split_ifs <;> norm_num) (fun _ => one_pos)
    (fun j => by split_ifs <;> norm_num) (by norm_num)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    norm_num)
    (by norm_num)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    norm_num)
  norm_num [Finset.prod_range_succ] at h ⊢

/-- Slow rates of the explicit family: `1/(i+1) → 0`. -/
noncomputable def slow (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

lemma slow_pos (i : ℕ) : 0 < slow i := by unfold slow; positivity

lemma slow_tendsto : Tendsto slow atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Non-vacuity of `hopfield_error_ratio_tendsto`: an explicit family satisfying all its
hypotheses, with `f = 1/2`, so the error ratio tends to `1/4`. -/
example : Tendsto (fun i => (slow i * ((slow i / (2 + slow i)) / (2 + slow i))) /
    (slow i * ((slow i / (1 + slow i)) / (1 + slow i)))) atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) := by
  refine hopfield_error_ratio_tendsto atTop (1 / 2) 1 1 1 (by norm_num) (by norm_num)
    one_pos one_pos one_pos (fun _ => 1) (fun _ => 2) slow (fun _ => 1) (fun _ => 2) slow
    (fun i => 1 / (1 + slow i)) (fun i => (slow i / (1 + slow i)) / (1 + slow i))
    (fun i => 1 / (2 + slow i)) (fun i => (slow i / (2 + slow i)) / (2 + slow i))
    (fun _ => two_pos) slow_pos (fun _ => two_pos) slow_pos
    (fun _ => by norm_num) (fun _ => by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; have := slow_pos i; field_simp
  · intro i; have := slow_pos i; field_simp
  · intro i; have := slow_pos i; field_simp
  · intro i; have := slow_pos i; field_simp
  · simpa using slow_tendsto
  · simpa using slow_tendsto

/-- Non-vacuity of `no_proofreading_error_ratio_tendsto` for the same family. -/
example : Tendsto (fun i => (slow i * (1 / (2 + slow i))) / (slow i * (1 / (1 + slow i))))
    atTop (𝓝 (1 / 2 : ℝ)) := by
  refine no_proofreading_error_ratio_tendsto atTop (1 / 2) 1 1 1 (by norm_num) (by norm_num)
    one_pos one_pos one_pos (fun _ => 1) (fun _ => 2) slow (fun i => 1 / (1 + slow i))
    (fun i => 1 / (2 + slow i)) (fun _ => two_pos) slow_pos (fun _ => by norm_num) ?_ ?_ ?_
  · intro i; have := slow_pos i; field_simp
  · intro i; have := slow_pos i; field_simp
  · simpa using slow_tendsto

end Coelestis.Biochemistry.Test
