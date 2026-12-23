import Coelestis.SolidElectronic.StarkStateSummability

/-! BS-43 · Zero hopping gives a site state (part of BS-17). Nonzero hopping still gives ℓ². -/
set_option autoImplicit false
namespace Coelestis.SolidElectronic

example (n : ℤ) : starkState 0 1 n n = 1 := by
  simp [starkState, Complex.besselJ_zero]

example : Summable (fun m : ℤ => ‖starkState 1 2 (-3) m‖ ^ 2) :=
  stark_state_summable_sq 1 2 (-3)

end Coelestis.SolidElectronic
