import Coelestis.QuantumFieldTheory.GellMannLowInvariantLine

/-! Known-answer checks for `GellMannLowInvariantLine`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    (gellMannLowIncomingPhase ε (2 : ℂ) t)⁻¹ * gellMannLowIncomingPhase ε 2 t = 1 := by
  exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

open Filter in
/-- Non-zero interaction on `ℂ`: `H₀ = 2`, `W = 3`, `v = 1`, `ε = 1/2`. The switched state
tends to `v` in the far past, and the interacting energy is `E₀ + w = 5`. -/
example : Tendsto (fun t => gellMannLowIncomingPhase (1 / 2) 3 t • (1 : ℂ)) atBot (nhds 1) ∧
    ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ + (3 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 1 = (5 : ℂ) • 1 := by
  have h := gellMannLow_invariantLine_exact (V := ℂ) ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    ((3 : ℂ) • ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ) 1 2 3
    (by simp) (by simp) (by simp) (1 / 2) (by norm_num)
  refine ⟨h.1, ?_⟩
  rw [h.2.2.2]
  norm_num

/-- Known answer: for real coupling the incoming phase has modulus one. -/
example (t : ℝ) : ‖gellMannLowIncomingPhase 2 3 t‖ = 1 := by
  unfold gellMannLowIncomingPhase
  rw [Complex.norm_exp]
  generalize (Real.exp (2 * t) / 2 : ℝ) = r
  simp

end Coelestis.QuantumFieldTheory
