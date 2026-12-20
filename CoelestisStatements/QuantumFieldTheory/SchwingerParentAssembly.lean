import CoelestisStatements.QuantumFieldTheory.SchwingerPauliIntegral
import CoelestisStatements.QuantumFieldTheory.SchwingerDiracRepresentation
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-- QF-03 parent assembly combining the concrete frame contraction check with Schwinger's parameter evaluation. -/
theorem schwinger_parent_assembly (alpha m : ℝ) (hm : 0 < m) :
    schwingerPauliParameterIntegral alpha m = alpha / (2 * Real.pi) ∧ schwingerFrameMetric 0 + schwingerFrameMetric 1 + schwingerFrameMetric 2 + schwingerFrameMetric 3 = -2 := by
  constructor
  · exact schwinger_pauli_parameter_integral alpha m hm
  · simpa [Fin.sum_univ_succ, add_assoc] using schwinger_frame_metric_zero_sum
end Coelestis.QuantumFieldTheory
