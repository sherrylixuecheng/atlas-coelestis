import Coelestis.Elasticity.EdgeAiryStress

set_option autoImplicit false
namespace Coelestis.Elasticity

example (C : ℝ) :
    -deriv (fun r => deriv (edgeAiry C r) 0 / r) 1 = C := by
  simpa using (edgeAiry_stress C 1 0 one_pos).2.2

example (C : ℝ) : deriv (deriv (fun r => edgeAiry C r 0)) 1 = 0 := by
  simpa using (edgeAiry_stress C 1 0 one_pos).2.1


/-- Off-axis point `r = 2`, `θ = π/2`: `σ_θθ = ∂²φ/∂r² = −C sin θ / r = −C/2`. -/
example (C : ℝ) : deriv (deriv (fun s => edgeAiry C s (Real.pi / 2))) 2 = -C / 2 := by
  rw [(edgeAiry_stress C 2 (Real.pi / 2) (by norm_num)).2.1, Real.sin_pi_div_two]
  ring

/-- Known answer at `r = 2`, `θ = π/2`: `∂φ/∂r = −C (log 2 + 1)`. -/
example (C : ℝ) : deriv (fun s => edgeAiry C s (Real.pi / 2)) 2 = -C * (Real.log 2 + 1) := by
  rw [edgeAiry_radial C 2 (Real.pi / 2) (by norm_num), Real.sin_pi_div_two, mul_one]

/-- `σ_rr = −C sin θ / r` at `r = 3`, `θ = π/6`: `−C/6`. -/
example (C : ℝ) :
    deriv (fun s => edgeAiry C s (Real.pi / 6)) 3 / 3 +
      deriv (deriv (edgeAiry C 3)) (Real.pi / 6) / 3 ^ 2 = -C / 6 := by
  rw [(edgeAiry_stress C 3 (Real.pi / 6) (by norm_num)).1, Real.sin_pi_div_six]
  ring

end Coelestis.Elasticity
