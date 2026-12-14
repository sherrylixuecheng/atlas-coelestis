import Coelestis.AMOPhysics.DopplerCooling

/-!
# Tests for AM-14 · Doppler cooling

A positive, weak beam intensity and a detuning of minus half a linewidth give a nonzero
restoring slope and an explicit diffusion–friction balance. Direct evaluation at resonance
and at one linewidth of red detuning checks the force and temperature definitions.
-/

namespace Coelestis.AMOPhysics.Test

example : HasDerivAt (dopplerForce 1 2 1 (1 / 10) (-1)) (-1 / 10) 0 := by
  have hDerivative := (doppler_force_linearization 1 2 1 (1 / 10) (-1) (by norm_num)).2
  exact hDerivative.congr_deriv (by norm_num [dopplerFriction])

example : (1 : ℝ) = dopplerThermalEnergy 1 2 (-1) := by
  apply doppler_thermal_energy_of_balance 1 2 1 (1 / 10) (-1) (1 / 10) 1 <;>
    norm_num [dopplerFriction]

example : dopplerThermalEnergy 1 2 (-1) = 1 := by
  have hMinimum := (doppler_temperature_minimum 1 2 (-1) (by norm_num) (by norm_num)
    (by norm_num)).2.mpr (by norm_num)
  norm_num at hMinimum
  exact hMinimum

example : dopplerForce 1 2 1 (1 / 10) 0 1 = 0 := by
  norm_num [dopplerForce]

example : dopplerThermalEnergy 1 2 (-2) = 5 / 4 := by
  norm_num [dopplerThermalEnergy]

end Coelestis.AMOPhysics.Test
