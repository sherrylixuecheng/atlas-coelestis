import Coelestis.ClassicalMechanics.KAMFourierHomological

/-! Known-answer checks for `KAMFourierHomological`. -/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example (θ ω : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => kamFourierPhase (fun _ : Fin 1 => (1 : ℤ))
      (fun i => θ i + s * ω i))
      (kamFourierPhase (fun _ : Fin 1 => (1 : ℤ)) (fun i => θ i + t * ω i) *
        ((ω 0 : ℂ) * Complex.I)) t := by
  simpa [kamFrequencyDivisor] using
    kam_phase_directional_derivative (fun _ : Fin 1 => (1 : ℤ)) θ ω t

end Coelestis.ClassicalMechanics
