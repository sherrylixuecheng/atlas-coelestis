import Coelestis.Microstructure.CahnHilliardProjectedFlux

/-! MK-15 · The unit test on a unit interval saturates the bound for constant flux. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

example (v : ℝ) : (∫ _x in (0 : ℝ)..1, v * 1) ^ 2 ≤
    ∫ _x in (0 : ℝ)..1, v ^ 2 := by
  exact flux_projection_sq_le zero_le_one (fun _ => v) (fun _ => 1)
    continuous_const continuous_const (by norm_num [intervalIntegral.integral_const])


/-- Non-constant flux `j x = x` projected on `g x = x/2` over `[0, 2]` (`∫ g² = 2/3 ≤ 1`).
Known answers: `∫₀² x·(x/2) dx = 4/3` and `∫₀² x² dx = 8/3`, so the bound reads
`16/9 ≤ 8/3`. -/
example : (∫ x in (0 : ℝ)..2, x * (x / 2)) ^ 2 ≤ ∫ x in (0 : ℝ)..2, x ^ 2 ∧
    (∫ x in (0 : ℝ)..2, x * (x / 2)) = 4 / 3 ∧ (∫ x in (0 : ℝ)..2, x ^ 2) = 8 / 3 := by
  refine ⟨flux_projection_sq_le (by norm_num) (fun x => x) (fun x => x / 2) continuous_id
    (continuous_id.div_const 2) ?_, ?_⟩
  · simp_rw [div_pow]
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  · have h : ∀ x : ℝ, x * (x / 2) = x ^ 2 / 2 := fun x => by ring
    simp_rw [h]
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num

end Coelestis.Microstructure
