import Coelestis.ManyBody.FermionicPairingCoordinates

set_option autoImplicit false
open Matrix
namespace Coelestis.ManyBody

example : (0 : Matrix (Fin 1) (Fin 1) ℂ).det = 0 := by
  apply fermionic_pairing_det_zero_of_odd 1 0 1 <;> simp

/-- An odd (three-mode) Bogoliubov pair with a non-zero pairing block:
`U = diag(3/5, 3/5, 1)`, `V = (4/5)·J ⊕ 0`, `W = U⁻¹ = diag(5/3, 5/3, 1)`. The theorem forces
`det V = 0` although `V ≠ 0`. -/
private noncomputable def U3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((3 / 5 : ℝ) : ℂ), 0, 0; 0, ((3 / 5 : ℝ) : ℂ), 0; 0, 0, 1]
private noncomputable def V3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, ((4 / 5 : ℝ) : ℂ), 0; -((4 / 5 : ℝ) : ℂ), 0, 0; 0, 0, 0]
private noncomputable def W3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((5 / 3 : ℝ) : ℂ), 0, 0; 0, ((5 / 3 : ℝ) : ℂ), 0; 0, 0, 1]

example : V3.det = 0 ∧ V3 0 1 ≠ 0 := by
  refine ⟨fermionic_pairing_det_zero_of_odd U3 V3 W3 ?_ ?_ ?_ ?_
    (by rw [Fintype.card_fin]; exact ⟨1, rfl⟩), by simp [V3]⟩
  all_goals
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [U3, V3, W3] <;> norm_cast <;> norm_num

end Coelestis.ManyBody
