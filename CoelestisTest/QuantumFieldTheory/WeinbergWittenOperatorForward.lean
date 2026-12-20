import Coelestis.QuantumFieldTheory.WeinbergWittenOperatorForward

/-! QF-22 · Trivial axial action on a helicity-zero state and a nonzero
forward generator matrix element on the same normalized state. -/
set_option autoImplicit false
open scoped InnerProductSpace
namespace Coelestis.QuantumFieldTheory

#check axial_operator_matrix_element_covariance
#check weinberg_witten_operator_forward_generator

example (θ : ℝ) :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = axialRotationPhase 0 (θ / 2) • (1 : ℂ) := by
  simp [axialRotationPhase]

example : ⟪(1 : ℂ), (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1⟫_ℂ = 1 := by
  rw [LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
  simp

end Coelestis.QuantumFieldTheory
