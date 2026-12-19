import Coelestis.QuantumFieldTheory.WightmanWeakSmearing

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

example : Continuous (fun t : ℝ => ⟪(1 : ℂ), (t : ℂ)⟫_ℂ) := by
  fun_prop

end Coelestis.QuantumFieldTheory
