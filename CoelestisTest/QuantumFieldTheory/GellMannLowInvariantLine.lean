import Coelestis.QuantumFieldTheory.GellMannLowInvariantLine

/-! Known-answer checks for `GellMannLowInvariantLine`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    (gellMannLowIncomingPhase ε (2 : ℂ) t)⁻¹ * gellMannLowIncomingPhase ε 2 t = 1 := by
  exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

end Coelestis.QuantumFieldTheory
