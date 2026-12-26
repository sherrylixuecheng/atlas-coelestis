import Coelestis.VibrationRotation.PoschlTellerTransmission

/-! VR-10 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

open QuantumMechanics Complex

/-- A concrete well with `m = κ = 1` and depth `N = 1`. -/
private def unitWell : PoschlTeller where
  m := 1
  κ := 1
  N := 1
  m_pos := one_pos
  κ_pos := one_pos
  N_pos := Nat.one_pos

/-- Known answer: at zero wavenumber the depth-one well transmits with sign `-1`. -/
example : poschlTellerTransmission unitWell 0 = -1 := by
  rw [poschlTellerTransmission_eq_prod]
  simp [unitWell, div_neg, div_self I_ne_zero]

/-- Non-vacuity: unit transmission probability at `k = 2`. -/
example : ‖poschlTellerTransmission unitWell 2‖ = 1 :=
  norm_poschlTellerTransmission unitWell 2

end Coelestis.VibrationRotation
