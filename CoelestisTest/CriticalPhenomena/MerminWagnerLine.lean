import Coelestis.CriticalPhenomena.MerminWagnerLine

open Coelestis.CriticalPhenomena

example : (1 / 2 : ℝ) ≤ merminWagnerLineIntegral 1 1 := by
  simpa using merminWagner_line_integral_lower 1 1 (by norm_num) (by norm_num)

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Non-unit field `h = 4`, cutoff `R = 3 ≥ √4 = 2`: the lower bound reads `1/4 ≤ ∫₀³ (r² + 4)⁻¹`. -/
example : (1 / 4 : ℝ) ≤ merminWagnerLineIntegral 3 4 := by
  have h := merminWagner_line_integral_lower 3 4 (by norm_num) (by rw [sqrt_four]; norm_num)
  rw [sqrt_four] at h
  norm_num at h
  linarith

/-- Known answer: `∫₀¹ (r² + 1)⁻¹ dr = arctan 1 = π/4`, consistent with the bound `1/2 ≤ π/4`. -/
example : merminWagnerLineIntegral 1 1 = Real.pi / 4 := by
  unfold merminWagnerLineIntegral
  have hcongr : (∫ r in (0 : ℝ)..1, (r ^ 2 + 1)⁻¹) = ∫ r in (0 : ℝ)..1, ((1 : ℝ) + r ^ 2)⁻¹ := by
    congr 1
    funext r
    rw [add_comm]
  rw [hcongr, integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero]

/-- The order-parameter bound at `h = 4`, `R = 3`, `K = 1`: `m² ≤ 2·1·√4 = 4`. -/
example (m : ℝ) (hbound : m ^ 2 * merminWagnerLineIntegral 3 4 ≤ 1) : m ^ 2 ≤ 4 := by
  have h :=
    merminWagner_line_order_bound m 3 4 1 (by norm_num) (by rw [sqrt_four]; norm_num) hbound
  rw [sqrt_four] at h
  linarith
