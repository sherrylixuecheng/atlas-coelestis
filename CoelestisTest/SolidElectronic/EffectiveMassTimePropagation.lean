import Coelestis.SolidElectronic.EffectiveMassTimePropagation

/-! A scalar zero Hamiltonian evolves a nonzero quasimode, and a real phase shift
gives a nonzero residual to which the estimate applies. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open NormedSpace

example (t : ℝ) : effectiveMassSchrodingerFlow (0 : ℂ →L[ℂ] ℂ) t 1 = 1 := by
  simp [effectiveMassSchrodingerFlow]

example (t : ℝ) (ht : 0 ≤ t) : ‖(1 : ℂ) - Complex.exp ((t : ℂ) * (-Complex.I))‖ ≤ t := by
  simpa [effectiveMassSchrodingerFlow] using
    effectiveMass_quasimode_time_error (0 : ℂ →L[ℂ] ℂ) (by simp) 1 1 t ht

end Coelestis.SolidElectronic
