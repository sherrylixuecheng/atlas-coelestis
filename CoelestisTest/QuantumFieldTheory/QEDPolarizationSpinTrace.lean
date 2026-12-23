import Coelestis.QuantumFieldTheory.QEDPolarizationSpinTrace

/-! QF-13 · At midpoint parameter the external-only term survives sign averaging. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example :
    (qedShiftedPolarizationTrace 0 1 1 1 (1 / 2) +
      qedShiftedPolarizationTrace (-0) 1 1 1 (1 / 2)) / 2 = -1 := by
  rw [qed_polarization_even_trace]
  norm_num [Matrix.trace_one]

/-- Non-scalar diagonal momenta `L = diag(1,2,0,0)`, `Q = diag(0,0,1,3)` with unit
currents at `x = 1/2`: the even part is `tr L² - (1/4) tr Q² = 5 - 10/4 = 5/2`. -/
example :
    (qedShiftedPolarizationTrace (Matrix.diagonal ![1, 2, 0, 0]) (Matrix.diagonal ![0, 0, 1, 3])
        1 1 (1 / 2) +
      qedShiftedPolarizationTrace (-Matrix.diagonal ![1, 2, 0, 0])
        (Matrix.diagonal ![0, 0, 1, 3]) 1 1 (1 / 2)) / 2 = 5 / 2 := by
  rw [qed_polarization_even_trace]
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
  norm_num

end Coelestis.QuantumFieldTheory
