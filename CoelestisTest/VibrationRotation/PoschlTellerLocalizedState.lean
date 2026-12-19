import Coelestis.VibrationRotation.PoschlTellerLocalizedState

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

example : (Real.cosh (2 * (0 : ℝ)))⁻¹ = 1 := by simp

example : Tendsto (fun t : ℝ => (Real.cosh (2 * t))⁻¹) atTop (𝓝 0) :=
  (poschl_teller_sech_decay (κ := 2) (by norm_num)).2.1

end Coelestis.VibrationRotation
