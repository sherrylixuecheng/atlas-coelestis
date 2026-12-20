import Coelestis.QuantumFieldTheory.SchwingerPositiveEnergyWeight

/-! The decoupled sweep interchanges the positive-energy component across the crossing. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : schwingerPositiveEnergyWeight 1 0 1 0 = 1 := by
  norm_num [schwingerPositiveEnergyWeight, Complex.normSq_apply]

example : schwingerPositiveEnergyWeight (-1) 0 1 0 = 0 := by
  norm_num [schwingerPositiveEnergyWeight, Complex.normSq_apply]

example : |schwingerPositiveEnergyWeight 1 0 1 0 - Complex.normSq 1| ≤ 2 * |(0 : ℝ)| / 1 :=
  schwinger_positive_energy_weight_error 1 0 (by norm_num) 1 0 (by simp)

end Coelestis.QuantumFieldTheory
