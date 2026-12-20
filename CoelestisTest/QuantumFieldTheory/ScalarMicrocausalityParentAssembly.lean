import Coelestis.QuantumFieldTheory.ScalarMicrocausalityParentAssembly
namespace Coelestis.QuantumFieldTheory
example : True := by trivial
#check scalar_microcausality_parent_finite_mode

example : _ := by
  exact scalar_microcausality_parent_finite_mode_operator_identity

example : _ := by
  exact scalar_microcausality_parent_finite_mode_solves_left_zero

example : _ := by
  exact scalar_microcausality_parent_finite_mode_equal_time_of_odd
end Coelestis.QuantumFieldTheory
