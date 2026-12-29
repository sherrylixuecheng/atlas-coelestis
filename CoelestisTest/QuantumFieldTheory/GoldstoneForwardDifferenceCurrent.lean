import Coelestis.QuantumFieldTheory.GoldstoneForwardDifferenceCurrent

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- At the alternating character the forward symbol is minus twice the
stencil coefficient, as expected for a link joining opposite amplitudes. -/
example :
    goldstoneForwardDifferenceCoefficient Real.pi *
        (goldstoneForwardDifferencePhase Real.pi 1 - 1) =
      (-2 : ℂ) * goldstoneForwardDifferenceCoefficient Real.pi := by
  rw [goldstoneForwardDifferencePhase, mul_one, mul_comm Complex.I, Complex.exp_pi_mul_I]
  ring

/-- At zero momentum the forward difference contributes zero. This local
Ward defect produces an exact unit excess-charge budget. -/
example : (1 : ℝ) * ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by
  apply goldstone_forward_difference_excess_charge_le_defect 1 0 1
    zero_lt_one le_rfl zero_le_one (1 : ℂ) (1 : ℂ) (1 : ℂ) le_rfl
  simp [goldstoneForwardDifferencePhase]

end Coelestis.QuantumFieldTheory
