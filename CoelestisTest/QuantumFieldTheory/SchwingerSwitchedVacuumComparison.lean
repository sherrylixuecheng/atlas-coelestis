import Coelestis.QuantumFieldTheory.SchwingerSwitchedVacuumComparison

/-! The endpoint amplitudes preserve ideal matching and handle a fully
mismatched prepared state. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : Complex.normSq (1 : ℂ) + Complex.normSq (0 : ℂ) = 1 ∧
    ‖(1 : ℂ)‖ ≤ 1 ∧ ‖(0 : ℂ)‖ ≤ 1 := by simp

example (α β : ℂ) : schwingerEndpointAmplitude α β 0 0 = α := by
  simp [schwingerEndpointAmplitude, schwingerEndpointFirst]

example : schwingerEndpointAmplitude (1 : ℂ) 0 1 0 = 0 := by
  simp [schwingerEndpointAmplitude, schwingerEndpointFirst]

end Coelestis.QuantumFieldTheory
