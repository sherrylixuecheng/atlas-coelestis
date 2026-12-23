import Coelestis.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-! Known-answer checks for `QEDVacuumPolarizationBeta`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : qedPolarizationLog 0 = 0 := by
  rw [qed_polarization_log_eval]
  norm_num

/-- Known answer at a nonzero scale: `t = 3` gives `3 / (6π²) = 1 / (2π²)`. -/
example : qedPolarizationLog 3 = 1 / (2 * Real.pi ^ 2) := by
  rw [qed_polarization_log_eval]
  field_simp
  ring

/-- At `e₀ = 2`, `t = 0` the running charge is `2` and the beta function gives
`de/dt = 2³ / (12π²) = 2 / (3π²)`. -/
example : HasDerivAt (qedOneLoopCharge 2) (2 / (3 * Real.pi ^ 2)) 0 := by
  have hLog : qedPolarizationLog 0 = 0 := by rw [qed_polarization_log_eval]; simp
  have hB : 0 < (2 : ℝ)⁻¹ ^ 2 - qedPolarizationLog 0 := by rw [hLog]; norm_num
  have hC : qedOneLoopCharge 2 0 = 2 := by
    rw [qedOneLoopCharge, hLog, sub_zero, inv_pow, Real.sqrt_inv, inv_inv,
      Real.sqrt_sq (by norm_num)]
  have h := qed_one_loop_beta 2 0 hB
  rw [hC] at h
  convert h using 1
  field_simp
  ring

end Coelestis.QuantumFieldTheory
