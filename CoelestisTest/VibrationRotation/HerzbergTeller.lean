import Coelestis.VibrationRotation.HerzbergTeller
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace CoelestisTest.VibrationRotation

open Coelestis.VibrationRotation

private abbrev H := EuclideanSpace ℂ (Fin 2)

private noncomputable def ground : H := EuclideanSpace.basisFun (Fin 2) ℂ 0
private noncomputable def excited : H := EuclideanSpace.basisFun (Fin 2) ℂ 1

/-- The two-level compression of the dimensionless normal coordinate `a + a†`. -/
private noncomputable def coordinate : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ excited ground).toLinearMap +
    (InnerProductSpace.rankOne ℂ ground excited).toLinearMap

private theorem basis_inner (i j : Fin 2) :
    inner ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i) (EuclideanSpace.basisFun (Fin 2) ℂ j) =
      if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal) i j

private theorem excited_ground : inner ℂ excited ground = 0 := by
  rw [excited, ground, basis_inner, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private theorem coordinate_ground : coordinate ground = excited := by
  have hGround : inner ℂ ground ground = 1 := by
    rw [ground, basis_inner, ite_eq_left rfl]
  simp only [coordinate, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, hGround, excited_ground, one_smul, zero_smul, add_zero]

/-- A normalized Condon-forbidden pair, with nonzero linear dipole, has unit line strength
in this two-level model when the slope is one. -/
example :
    ‖htAmplitude (0 : ℂ) (fun _ : Unit => 1) (fun _ => coordinate) excited ground‖ ^ 2 = 1 := by
  have hExcited : inner ℂ excited excited = 1 := by
    rw [excited, basis_inner, ite_eq_left rfl]
  simp only [htAmplitude_eq, zero_mul, zero_add, Fintype.sum_unique, coordinate_ground,
    hExcited, one_mul, norm_one, one_pow]

/-- The same transition has zero line strength in the constant-dipole model. -/
example (μ₀ : ℂ) :
    htAmplitude μ₀ (fun _ : Unit => 0) (fun _ => coordinate) excited ground = 0 := by
  simp [htAmplitude_eq, excited_ground]

private theorem excited_excited : inner ℂ excited excited = 1 := by
  rw [excited, basis_inner, ite_eq_left rfl]

/-- Known answer with a nonzero Condon term `μ₀ = 2` and slope `3`: the Franck–Condon part
vanishes by orthogonality and the Herzberg–Teller part gives amplitude `3`. -/
example : htAmplitude (2 : ℂ) (fun _ : Unit => 3) (fun _ => coordinate) excited ground = 3 := by
  simp only [htAmplitude_eq, excited_ground, mul_zero, zero_add, Fintype.sum_unique,
    coordinate_ground, excited_excited, mul_one]

/-- The intensity criterion with slope `3`: the Condon-forbidden line is allowed. -/
example : 0 < ‖htAmplitude (0 : ℂ) (fun _ : Unit => 3) (fun _ => coordinate) excited ground‖ ^ 2 := by
  rw [htIntensity_pos_iff _ _ _ _ _ rfl]
  simp only [Fintype.sum_unique, coordinate_ground, excited_excited, mul_one]
  norm_num

end CoelestisTest.VibrationRotation
