import Coelestis.VibrationRotation.FockSchrodingerRaising

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open BosonicLean.Fock

example : (formalOscillatorKet (0 : Fin 1 →₀ ℕ)).coeff 0 = 1 := by
  simp [formalOscillatorKet]

example : sqrtC 1 = 1 := by simp [sqrtC]

end Coelestis.VibrationRotation
