import Coelestis.ContinuumMechanics.PlanarMaterialJacobian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace Coelestis.ContinuumMechanics

open Matrix

/-- Stretch the first axis at rate two and keep the second axis fixed. -/
example : HasDerivAt (fun t : ℝ ↦ (!![2 * t, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det) 2 1 := by
  let F (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2 * t, 0; 0, 1]
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have h := planar_material_jacobian_derivative F L 1 (by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [F, L, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact hasDerivAt_const_mul (2 : ℝ) | apply hasDerivAt_const)
  convert h using 1
  norm_num [F, L, Matrix.det_fin_two]

end Coelestis.ContinuumMechanics
