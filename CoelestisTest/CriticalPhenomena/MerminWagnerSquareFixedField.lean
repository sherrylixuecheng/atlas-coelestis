import Coelestis.CriticalPhenomena.MerminWagnerSquareFixedField

open Coelestis.CriticalPhenomena Filter Topology

example : -Real.log (3*(1/4)) ≤
    6 * (1/4)^2 * merminWagnerSquareModes 4 (1/4) (1/4) := by
  apply mw_square_fixed_field <;> norm_num

example : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply mw_square_zero_field _ 1
  exact Eventually.of_forall fun _ => by norm_num

/-- A nonzero magnetization family M(b) = b meets the infrared hypothesis with K = 1:
−log(3b) ≤ 1/(3b) gives b² · (−log(3b)) ≤ b/3 ≤ 6 for 0 < b < 1. -/
example : (fun b : ℝ => b) 1 ≠ 0 ∧ Tendsto (fun b : ℝ => b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨one_ne_zero, mw_square_zero_field _ 1 ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with b hb
  have hpos : 0 < b := hb.1
  have hlog : -Real.log (3 * b) ≤ 1 / (3 * b) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / (3 * b) by positivity)
    rw [one_div, Real.log_inv] at this
    rw [one_div]
    linarith [inv_pos.mpr (show 0 < 3 * b by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg b)
  have hval : b ^ 2 * (1 / (3 * b)) = b / 3 := by field_simp <;> ring
  rw [hval] at hmul
  linarith [hb.2]
