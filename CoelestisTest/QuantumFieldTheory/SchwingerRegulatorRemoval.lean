import Coelestis.QuantumFieldTheory.SchwingerRegulatorRemoval

section

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : (2 * (1 / 2 : ℝ) * (1 - 1 / 2)^2) / ((1 - 1 / 2)^2 + (1 / 2 : ℝ) * 0) = 1 := by
  simpa using schwinger_pauli_parameter_zero_mass (1 / 2) (by norm_num)

end Coelestis.QuantumFieldTheory

end

section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : Tendsto (fun «λ» : ℝ => 2 / (2 * Real.pi) *
    (∫ z in (0 : ℝ)..1, regulatedPauliWeight 1 «λ» z)) (𝓝 0)
    (𝓝 (2 / (2 * Real.pi))) :=
  schwinger_photon_mass_removal 2 1 (by norm_num)

end Coelestis.QuantumFieldTheory

end
