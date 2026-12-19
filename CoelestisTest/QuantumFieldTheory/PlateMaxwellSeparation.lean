import Coelestis.QuantumFieldTheory.PlateMaxwellSeparation

/-! Known-answer checks for `PlateMaxwellSeparation`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex

example : plateFourierCurl 1 (fun _ => ![0, 1, 0]) 0 = ![0, 0, I] := by
  ext i
  fin_cases i <;> simp [plateFourierCurl]

end Coelestis.QuantumFieldTheory
