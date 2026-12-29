import Coelestis.QuantumFieldTheory.WeinbergWittenRepresentation

/-! QF-22 · Known answers for the circular coefficients and a witness of the representation
hypotheses: the axial rotations and the flip inside the unit group of 4×4 matrices, the trivial
representation on `ℂ`, a rank-zero (scalar charge) operator and helicity zero. -/

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory Complex Matrix Filter
open scoped InnerProductSpace Topology

/-- The positive circular vector has coordinates `(0, 0, 1, 0)`. -/
example : axialCircularCoeff (axialCircularVector 2) = ![0, 0, 1, 0] := by
  ext i
  fin_cases i <;> simp [axialCircularCoeff, axialCircularVector]

private theorem rot_mul_neg (θ : ℝ) :
    axialPhysicalRotation θ * axialPhysicalRotation (-θ) = 1 := by
  have hc := Complex.cos_sq_add_sin_sq (θ : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialPhysicalRotation, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination hc | linear_combination (-1 : ℂ) * hc

private noncomputable def rotUnit (θ : ℝ) : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨axialPhysicalRotation θ, axialPhysicalRotation (-θ), rot_mul_neg θ,
    by simpa using rot_mul_neg (-θ)⟩

private theorem flip_mul_flip : axialFlip * axialFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axialFlip, Matrix.mul_apply, Fin.sum_univ_four]

private def flipUnit : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨axialFlip, axialFlip, flip_mul_flip, flip_mul_flip⟩

example : |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ) :=
  weinberg_witten_representation_bound (H := ℂ) (r := 0) 0 1 (fun _ x y => by simp)
    (Units.coeHom _) rotUnit (fun _ => rfl) flipUnit
    (fun θ => Units.ext (axial_flip_conj θ))
    (MultilinearMap.constOfIsEmpty (RingHom.id ℂ) (fun _ : Fin 0 => Fin 4 → ℂ)
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (fun _ _ _ => by simp)
    (fun _ => 1) (fun _ θ => by simp [axialRotationPhase]) (fun _ => 1)
    (fun _ => LinearMap.proj (Fin.elim0 : Fin 0 → Fin 4)) LinearMap.id 1 1 (by simp)
    (by simp) one_ne_zero (by simp)

end CoelestisTest.QuantumFieldTheory
