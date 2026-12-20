import Coelestis.AdvancedQuantum.AharonovBohmPolarGauge

/-! QA-11 tests for the shift of an integer flux quantum in polar coordinates. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

-- A constant input and a unit flux shift satisfy the angular regularity hypotheses.
example (r θ : ℝ) :
    abPolarKinetic (1 / 2 + 1) (fun _ t => abRingMode 1 t) r θ =
      abRingMode 1 θ * abPolarKinetic (1 / 2) (fun _ _ => 1) r θ := by
  have hMomentum : DifferentiableAt ℝ (abRingMomentum (1 / 2) (fun _ => 1)) θ := by
    have hConstant : abRingMomentum (1 / 2) (fun _ => 1) =
        fun _ : ℝ => -(↑(1 / 2 : ℝ) : ℂ) := by
      funext t
      simp [abRingMomentum]
    rw [hConstant]
    exact differentiableAt_const _
  simpa using ab_polar_integer_gauge (1 / 2) 1 (fun _ _ => 1) r θ
    (differentiable_const 1) hMomentum

-- The shifted constant field at angle zero has angular energy (1 - 3/2)².
example : abPolarKinetic (3 / 2) (fun _ t => abRingMode 1 t) 1 0 = (1 / 4 : ℂ) := by
  simp only [abPolarKinetic, deriv_const', deriv_const, mul_zero, sub_zero, zero_add]
  change abRingMomentum (3 / 2) (abRingMomentum (3 / 2) (abRingMode 1)) 0 = _
  rw [abRing_mode_energy]
  norm_num [abRingMode]

end Coelestis.AdvancedQuantum
