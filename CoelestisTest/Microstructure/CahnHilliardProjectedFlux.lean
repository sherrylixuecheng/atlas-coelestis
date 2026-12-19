import Coelestis.Microstructure.CahnHilliardProjectedFlux

/-! MK-15 · The unit test on a unit interval saturates the bound for constant flux. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

example : (∫ _x in (0 : ℝ)..1, (2 : ℝ) * 1) ^ 2 = 4 := by
  norm_num [intervalIntegral.integral_const]

example (v : ℝ) : (∫ _x in (0 : ℝ)..1, v * 1) ^ 2 ≤
    ∫ _x in (0 : ℝ)..1, v ^ 2 := by
  exact flux_projection_sq_le zero_le_one (fun _ => v) (fun _ => 1)
    continuous_const continuous_const (by norm_num [intervalIntegral.integral_const])

end Coelestis.Microstructure
