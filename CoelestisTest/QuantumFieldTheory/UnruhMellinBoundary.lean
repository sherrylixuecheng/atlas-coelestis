import Coelestis.QuantumFieldTheory.UnruhMellinBoundary

/-! Known-answer checks for `UnruhMellinBoundary`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex

example :
    ‖unruhMellinCoefficient 1 0 (-I)‖ = ‖unruhMellinCoefficient 1 0 I‖ := by
  simpa using unruh_mellin_boundary_amplitude_ratio 1 0

end Coelestis.QuantumFieldTheory
