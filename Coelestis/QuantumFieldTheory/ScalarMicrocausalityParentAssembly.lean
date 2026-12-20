import Coelestis.QuantumFieldTheory.ScalarMicrocausalityBridge
import Coelestis.QuantumFieldTheory.FiniteModeKGCCRBridge
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-! Human references: Wightman, Streater--Wightman, and Haag. This is a
conditional finite-mode bridge from spacelike kernel vanishing. -/
theorem scalar_microcausality_parent_finite_mode : _ := by
  exact finiteKG_microcausal_of_spacelike_vanishing

theorem scalar_microcausality_parent_finite_mode_operator_identity : _ := by
  exact finiteKGOperatorKernel_operator_identity

theorem scalar_microcausality_parent_finite_mode_solves_left_zero : _ := by
  exact finiteKGOperatorKernel_solves_left_zero

theorem scalar_microcausality_parent_finite_mode_equal_time_of_odd : _ := by
  exact finiteKGOperatorKernel_equal_time_of_odd
end Coelestis.QuantumFieldTheory
