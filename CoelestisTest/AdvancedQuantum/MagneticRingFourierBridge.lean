import Coelestis.AdvancedQuantum.MagneticRingFourierBridge

/-! Known-answer checks for `MagneticRingFourierBridge`. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : abAngularCoeff (fun _ => 1) 0 = 1 := by
  rw [abAngularCoeff]
  simp [abRingMode, Complex.real_smul, Real.pi_ne_zero, mul_assoc]

end Coelestis.AdvancedQuantum
