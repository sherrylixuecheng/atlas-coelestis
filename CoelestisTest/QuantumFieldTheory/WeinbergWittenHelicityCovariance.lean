import Coelestis.QuantumFieldTheory.WeinbergWittenHelicityCovariance

/-! Known-answer checks for `WeinbergWittenHelicityCovariance`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex Matrix

example (θ : ℝ) : axialPhysicalRotation θ *ᵥ axialCircularVector 2 =
    axialRotationPhase 1 θ • axialCircularVector 2 := by
  simpa using axial_physical_rotation_character θ 2

end Coelestis.QuantumFieldTheory
