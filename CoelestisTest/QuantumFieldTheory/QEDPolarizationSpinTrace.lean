import Coelestis.QuantumFieldTheory.QEDPolarizationSpinTrace

/-! QF-13 · At midpoint parameter the external-only term survives sign averaging. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example :
    (qedShiftedPolarizationTrace 0 1 1 1 (1 / 2) +
      qedShiftedPolarizationTrace (-0) 1 1 1 (1 / 2)) / 2 = -1 := by
  rw [qed_polarization_even_trace]
  norm_num [Matrix.trace_one]

end Coelestis.QuantumFieldTheory
