import Coelestis.ManyBody.FermionicCARCanonical

open Matrix
open scoped Matrix
namespace Coelestis.ManyBody

example (L R : Matrix.unitaryGroup (Fin 2) ℂ) :
    let B := L.valᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (R.valᴴ)ᵀ
    B * Bᴴ = 1 := by
  simpa using (fermionic_rotate_car 0 1 L R (by simp) (by simp)).1

example (L R : Matrix.unitaryGroup (Fin 2) ℂ) :
    let D := L.valᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * R.val
    D * Dᴴ = 1 := by
  simpa using (fermionic_rotate_car 1 0 L R (by simp) (by simp)).1


/-- A genuine BCS-type Bogoliubov pair on two modes: `U = (3/5)·1`, `V = (4/5)·J` with the
antisymmetric `J = [[0, 1], [−1, 0]]` (`u² + v² = 1`). Both CAR relations hold before rotation. -/
private noncomputable def Ub : Matrix (Fin 2) (Fin 2) ℂ := !![((3 / 5 : ℝ) : ℂ), 0; 0, ((3 / 5 : ℝ) : ℂ)]
private noncomputable def Vb : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((4 / 5 : ℝ) : ℂ); -((4 / 5 : ℝ) : ℂ), 0]

private theorem Ub_Vb_normal : Ub * Ubᴴ + Vb * Vbᴴ = 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [Ub, Vb] <;> norm_cast <;> norm_num

private theorem Ub_Vb_pair : Ub * Vbᵀ + Vb * Ubᵀ = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [Ub, Vb] <;> ring

/-- The rotated pair `(L† U R, L† V R̄)` still satisfies both CAR relations. -/
example (L R : Matrix.unitaryGroup (Fin 2) ℂ) :
    let D := L.valᴴ * Ub * R.val
    let B := L.valᴴ * Vb * (R.valᴴ)ᵀ
    D * Dᴴ + B * Bᴴ = 1 ∧ D * Bᵀ + B * Dᵀ = 0 :=
  fermionic_rotate_car Ub Vb L R Ub_Vb_normal Ub_Vb_pair

end Coelestis.ManyBody
