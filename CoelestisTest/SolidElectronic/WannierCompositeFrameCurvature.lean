import Coelestis.SolidElectronic.WannierCompositeFrameCurvature

/-!
# BS-15 · A two-column frame in three orbitals

The constant frame witnesses the periodic flux theorem at rank two.
Two independent tangent variations in the remaining orbital give
a nonzero pointwise curvature trace.
-/

set_option autoImplicit false

open Coelestis.SolidElectronic Matrix MeasureTheory Set
open scoped Matrix

namespace CoelestisTest.SolidElectronic

private def compU : Matrix (Fin 3) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 0, 0]

private def compV : Matrix (Fin 3) (Fin 2) ℂ :=
  !![0, 0; 0, 0; 1, 0]

private noncomputable def compW : Matrix (Fin 3) (Fin 2) ℂ :=
  !![0, 0; 0, 0; Complex.I, 0]

private theorem comp_ortho : compUᴴ * compU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compU, Matrix.mul_apply, Fin.sum_univ_three]

private theorem comp_tangentV : compVᴴ * compU + compUᴴ * compV = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compU, compV, Matrix.mul_apply, Fin.sum_univ_three]

private theorem comp_tangentW : compWᴴ * compU + compUᴴ * compW = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compU, compW, Matrix.mul_apply, Fin.sum_univ_three]

example :
    Matrix.trace ((compU * compUᴴ) *
      ((compV * compUᴴ + compU * compVᴴ) * (compW * compUᴴ + compU * compWᴴ) -
        (compW * compUᴴ + compU * compWᴴ) * (compV * compUᴴ + compU * compVᴴ))) =
      2 * Complex.I := by
  rw [wannier_composite_projector_trace compU compV compW comp_ortho comp_tangentV comp_tangentW]
  simp [compV, compW, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

example :
    IntegrableOn (wannierProjectorTraceCurvature
      (fun _ : ℝ × ℝ => compU * compUᴴ) (1, 0) (0, 1)) (Icc (0, 0) (1, 1)) ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (fun _ : ℝ × ℝ => compU * compUᴴ) (1, 0) (0, 1) k) = 0 := by
  have hab : ((0, 0) : ℝ × ℝ) ≤ (1, 1) := by exact ⟨by norm_num, by norm_num⟩
  exact wannier_composite_periodic_projector_flux_zero (fun _ => compU) (0, 0) (1, 1) hab
    (fun _ _ => contDiff_const) (fun _ => comp_ortho) (fun _ => rfl) (fun _ => rfl)

end CoelestisTest.SolidElectronic
