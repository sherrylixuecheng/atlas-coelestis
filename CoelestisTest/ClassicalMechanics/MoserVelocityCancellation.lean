import Coelestis.ClassicalMechanics.MoserVelocityCancellation

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open scoped Matrix

private def canonicalForm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private theorem canonicalForm_det : canonicalForm.det = 1 := by
  norm_num [canonicalForm, Matrix.det_fin_two_of]

-- For α = (2, 3), its negative contraction determines X = (-3, 2).
example : moserVelocity canonicalForm ![2, 3] = ![-3, 2] := by
  have hInv : IsUnit canonicalForm.det := by
    rw [canonicalForm_det]
    exact isUnit_one
  have hCandidate : ![(-3 : ℝ), 2] ᵥ* canonicalForm = -![2, 3] := by
    funext i
    fin_cases i <;> norm_num [canonicalForm, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  rw [moserVelocity, ← hCandidate, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hInv, Matrix.vecMul_one]

end Coelestis.ClassicalMechanics
