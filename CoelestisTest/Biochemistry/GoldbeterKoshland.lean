import Coelestis.Biochemistry.GoldbeterKoshland

/-! BC-10 checks of the steady-state balance, physical root and response ratio.

Non-vacuity: `r = 3/2`, `j₁ = 1`, `j₂ = 1/2` satisfy the positivity hypotheses, and the
uniqueness theorem identifies the hand-checked steady state `x = 1/2` as the physical root.
Known answers: equal capacities give `j₂ / (j₁ + j₂) = 1/2` at `j₁ = j₂ = 1`; the closed
ratio formula at `j₁ = j₂ = 1/10` gives `81/25`. -/

set_option autoImplicit false

namespace Coelestis.Biochemistry.Test

open Set

/-- The asymmetric positive parameters have an interior steady state. -/
example : (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ gkFlux (3 / 2) 1 (1 / 2) (1 / 2) = 0 := by
  norm_num [gkFlux]

/-- The rationalized quadratic root returns this same fraction. -/
example : gkResponse (3 / 2) 1 (1 / 2) = 1 / 2 := by
  have h₄₉ : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₁₆ : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [gkResponse, h₄₉, h₁₆]

/-- Symmetric normalized Michaelis constants of one tenth give a 90%/10% ratio of 3.24. -/
example : gkResponseRatio (1 / 10) (1 / 10) = 81 / 25 := by
  norm_num [gkResponseRatio, gkInput]

/-- The uniqueness theorem applied to the hand-checked steady state. -/
example : gkResponse (3 / 2) 1 (1 / 2) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) = gkResponse (3 / 2) 1 (1 / 2) := by
  obtain ⟨hmem, hiff⟩ := gk_response_unique (3 / 2) 1 (1 / 2) (by norm_num) one_pos (by norm_num)
  exact ⟨hmem, (hiff (1 / 2) ⟨by norm_num, by norm_num⟩).1 (by norm_num [gkFlux])⟩

/-- Equal capacities: the response is `j₂ / (j₁ + j₂) = 1/2`. -/
example : gkResponse 1 1 1 = 1 / 2 := by
  rw [gk_response_at_one 1 1 one_pos one_pos]
  norm_num

/-- The closed ratio formula reproduces `81/25` at `j₁ = j₂ = 1/10`. -/
example : 81 * ((1 / 10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) /
    ((1 / 10 + 9 / 10) * (1 / 10 + 9 / 10)) = 81 / 25 := by
  rw [← gk_responseRatio_eq (1 / 10) (1 / 10) (by norm_num) (by norm_num)]
  norm_num [gkResponseRatio, gkInput]

/-- The input needed for a 90% response is positive and inverts the response map. -/
example : gkResponse (gkInput (1 / 10) (1 / 10) (9 / 10)) (1 / 10) (1 / 10) = 9 / 10 :=
  (gk_input_response (1 / 10) (1 / 10) (9 / 10) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩).2

end Coelestis.Biochemistry.Test
