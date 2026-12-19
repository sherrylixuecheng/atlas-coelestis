import Coelestis.Microstructure.CahnHilliardPrimitiveLength

/-! MK-15 · Zero concentration has zero primitive length. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example (D t : ℝ) : chPrimitiveLength D (fun _ _ => 0) t = 0 := by
  simp [chPrimitiveLength, chCenteredPrimitive, chPrimitive]

end Coelestis.Microstructure
