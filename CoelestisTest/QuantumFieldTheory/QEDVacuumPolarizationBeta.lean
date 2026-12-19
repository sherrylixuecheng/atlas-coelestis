import Coelestis.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-! Known-answer checks for `QEDVacuumPolarizationBeta`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : qedPolarizationLog 0 = 0 := by
  rw [qed_polarization_log_eval]
  norm_num

end Coelestis.QuantumFieldTheory
