import Coelestis.QuantumInformation.NielsenAdaptiveMajorization

/-! A rectangular coefficient matrix has unit weight and survives a one-branch Bob phase. -/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix ThreeQubitMajorization
open scoped ComplexOrder

private def rowState : Matrix (Fin 1) (Fin 2) ℂ := fun _ j => if j = 0 then 1 else 0

private theorem rowState_weight : (rowStateᴴ * rowState).trace.re = 1 := by
  simp [Matrix.trace, Matrix.mul_apply, rowState]

example : loccSchmidtTail 0 rowState = 1 := by
  unfold loccSchmidtTail
  rw [posTrace_sub_scalar_eq (isHermitian_conjTranspose_mul_self rowState)]
  simp only [zero_mul, sub_zero]
  rw [← posTrace_eq_sum_eigenvalues₀ (isHermitian_conjTranspose_mul_self rowState),
    posTrace_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self rowState), rowState_weight]

example : Majorizes (isHermitian_conjTranspose_mul_self rowState)
    (isHermitian_conjTranspose_mul_self rowState) := by
  let T := LOCCTree.bob (fun _ : Fin 1 => -(1 : Matrix (Fin 2) (Fin 2) ℂ))
    (by simp) (fun _ => LOCCTree.leaf : Fin 1 → LOCCTree (Fin 1) (Fin 2))
  apply nielsen_of_adaptive_pure_protocol T rowState rowState rowState_weight rowState_weight
  intro j
  refine ⟨(-1 : ℂ), ?_⟩
  simp

end Coelestis.QuantumInformation
