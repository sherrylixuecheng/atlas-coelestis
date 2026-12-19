import Coelestis.SolidElectronic.EffectiveMassBandLeakage

/-! BS-09 · An already band-aligned state has zero leakage. -/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

example (a : ℂ) : effectiveMassLeakage (1 : ℂ) a = 0 := by
  simp [effectiveMassLeakage, RCLike.inner_apply, smul_eq_mul]

end Coelestis.SolidElectronic
