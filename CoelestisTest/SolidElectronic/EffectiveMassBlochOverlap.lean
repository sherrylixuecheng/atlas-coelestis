import Coelestis.SolidElectronic.EffectiveMassBlochOverlap

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open scoped InnerProductSpace

/-- A constant unit Bloch frame has exactly zero overlap error. -/
example (p q : ℝ) : ‖1 - ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ‖ ≤ 0 := by
  have h := norm_one_sub_blochOverlap_le (fun _ => (1 : ℂ))
    (fun _ => norm_one) (L := 0)
    (LipschitzWith.of_dist_le_mul (fun _ _ => by simp)) p q
  simpa using h

end Coelestis.SolidElectronic
