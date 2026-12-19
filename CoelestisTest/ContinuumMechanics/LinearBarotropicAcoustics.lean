import Coelestis.ContinuumMechanics.LinearBarotropicAcoustics

/-!
# FL-24 tests

For `P(ρ)=ρ²` at density three, the pressure variation of a perturbation
with amplitude two is twelve. A separate unit-speed example checks the
hypotheses and the wave equation for a nonconstant longitudinal disturbance.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

example : HasDerivAt (fun ε : ℝ => (3 + ε * 2) ^ 2) 12 0 := by
  have hp : HasDerivAt (fun ρ : ℝ => ρ ^ 2) 6 3 := by
    convert (hasDerivAt_id' (3 : ℝ)).pow 2 using 1
    norm_num
  convert
    barotropic_pressure_first_variation (fun ρ => ρ ^ 2) 3 2 hp.differentiableAt using 1
  rw [hp.deriv]
  norm_num

example (t x : ℝ) :
    deriv (fun s => deriv (fun a => a + x) s) t =
      deriv (id : ℝ → ℝ) 1 * deriv (deriv (fun b => t + b)) x := by
  apply linear_barotropic_acoustic_wave id 1 (fun t x => t + x) (fun t x => -(t + x))
  all_goals norm_num [deriv.neg, deriv_add_const, deriv_const_add]

end Coelestis.ContinuumMechanics.Test
