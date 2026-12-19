import Coelestis.QuantumFieldTheory.SingleModeFieldCore

/-! Known-answer checks for `SingleModeFieldCore`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open BosonicLean.Fock

example : singleModeField (Finsupp.single 0 (1 : ℂ)) = Finsupp.single 1 1 := by
  simp [singleModeField, singleModeFieldColumn, sqrtC]

end Coelestis.QuantumFieldTheory
