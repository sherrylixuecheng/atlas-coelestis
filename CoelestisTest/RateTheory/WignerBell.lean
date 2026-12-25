import Coelestis.RateTheory.WignerBell

/-!
# RT-12 · Wigner and Bell corrections

Use `x = 1` to instantiate both temperature-domain hypotheses and `x = π/2` to check
the Bell factor where the sine is exactly one.

For the thermal average take the transmission of a barrier with `hbar = 1` and `ωBarrier = π`.
At `β = 1` (`β hbar ωBarrier = π`) the integral converges and the correction is `π / 2`; at
`β = 3` (`β hbar ωBarrier = 3π`, below the crossover temperature) the integral diverges.
-/

namespace Coelestis.RateTheory.Test

open MeasureTheory

example : 1 < bellParabolicFactor 1 ∧
    0 < bellParabolicFactor 1 - wignerParabolicFactor 1 ∧
    bellParabolicFactor 1 - wignerParabolicFactor 1 ≤ 1 / 30 := by
  refine ⟨one_lt_bellParabolicFactor 1 one_pos (by linarith [Real.two_le_pi]), ?_⟩
  simpa using bellParabolicFactor_sub_wigner_bounds 1 one_pos le_rfl

example : wignerParabolicFactor 1 = 7 / 6 := by
  norm_num [wignerParabolicFactor]

example : bellParabolicFactor (Real.pi / 2) = Real.pi / 2 := by
  simp [bellParabolicFactor, Real.sin_pi_div_two]

/-- Transmission of the inverted parabola with `hbar = 1` and `ωBarrier = π`. -/
private noncomputable def piBarrierTransmission (E : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(2 * Real.pi * E / (1 * Real.pi))))

example : Integrable fun E => piBarrierTransmission E * Real.exp (-(1 * E)) :=
  (integrable_parabolicTransmission_iff one_pos one_pos Real.pi_pos (fun _ => rfl)).2
    (by nlinarith [Real.pi_pos])

example : thermalTunnellingCorrection 1 piBarrierTransmission = Real.pi / 2 := by
  rw [thermalTunnellingCorrection_parabolic (transmission := piBarrierTransmission) one_pos one_pos Real.pi_pos (fun _ => rfl)
    (by nlinarith [Real.pi_pos])]
  simp [bellParabolicFactor, Real.sin_pi_div_two]

/-- Below the crossover temperature the thermal integral diverges, so `x < π` is needed. -/
example : ¬ Integrable fun E => piBarrierTransmission E * Real.exp (-(3 * E)) := by
  rw [integrable_parabolicTransmission_iff (transmission := piBarrierTransmission) (by norm_num) one_pos Real.pi_pos (fun _ => rfl)]
  nlinarith [Real.pi_pos]

/-- At `β = 1 / π` (`β hbar ωBarrier = 1`) the high-temperature hypotheses hold together. -/
example : thermalTunnellingCorrection (1 / Real.pi) piBarrierTransmission -
      wignerParabolicFactor (1 / Real.pi * 1 * Real.pi / 2) ≤
    (1 / Real.pi * 1 * Real.pi / 2) ^ 4 / 30 :=
  (thermalTunnellingCorrection_sub_wigner_bounds (by positivity) one_pos Real.pi_pos
    (fun _ => rfl) (by field_simp [Real.pi_pos.ne']; norm_num)).2

end Coelestis.RateTheory.Test
