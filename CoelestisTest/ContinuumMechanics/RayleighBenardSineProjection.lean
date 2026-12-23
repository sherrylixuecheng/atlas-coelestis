import Coelestis.ContinuumMechanics.RayleighBenardSineProjection

/-! Tests for FL-20 (`RayleighBenardSineProjection`).

Known answers for the sine coefficient (zero profile, zeroth mode, and the
constant `-2` on the first mode, `-4/π`), and a witness for
`rayleigh_sine_project_second_derivative` with the Dirichlet profile
`u z = z - z²`, `u' z = 1 - 2z`, `u'' = -2`, on the first mode. -/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral
namespace Coelestis.ContinuumMechanics

example (n : ℕ) : rayleighSineCoefficient n (fun _ => 0) = 0 := by simp [rayleighSineCoefficient]

example : rayleighSineCoefficient 0 (fun x => x ^ 2) = 0 := by simp [rayleighSineCoefficient]

/-- Known answer: `∫₀¹ -2 sin(π z) dz = -4/π`. -/
example : rayleighSineCoefficient 1 (fun _ => -2) = -4 / Real.pi := by
  unfold rayleighSineCoefficient
  simp only [Nat.cast_one, one_mul]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero]
  simp only [smul_eq_mul, integral_sin, mul_zero, mul_one, Real.cos_zero, Real.cos_pi]
  ring

/-- Witness: the parabolic profile `z - z²` satisfies every hypothesis. -/
example :
    rayleighSineCoefficient 1 (fun _ => -2) =
      -((1 : ℕ) * Real.pi) ^ 2 * rayleighSineCoefficient 1 (fun z => z - z ^ 2) :=
  rayleigh_sine_project_second_derivative 1 (fun z => z - z ^ 2) (fun z => 1 - 2 * z)
    (fun _ => -2)
    (fun z => ((hasDerivAt_id' (x := z)).sub (hasDerivAt_pow 2 z)).congr_deriv (by norm_num))
    (fun z => (((hasDerivAt_id' (x := z)).const_mul (2 : ℝ)).const_sub 1).congr_deriv
      (by norm_num))
    continuous_const (by norm_num) (by norm_num)

end Coelestis.ContinuumMechanics
