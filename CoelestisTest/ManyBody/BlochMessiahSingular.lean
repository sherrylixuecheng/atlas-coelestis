import Coelestis.ManyBody.BlochMessiahSingular

/-! MB-19 · The all-hole endpoint and a single particle/hole exchange. -/

open Matrix
namespace Coelestis.ManyBody

example :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 0
    let V : Matrix (Fin 2) (Fin 2) ℂ := 1
    U.det = 0 ∧ U * Uᴴ + V * Vᴴ = 1 ∧ U * Vᵀ + V * Uᵀ = 0 := by
  simp

example :
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 0, 0]
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    U.det = 0 ∧ U * Uᴴ + V * Vᴴ = 1 ∧ U * Vᵀ + V * Uᵀ = 0 := by
  dsimp only
  refine ⟨by simp [Matrix.det_fin_two], ?_, ?_⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Fin.sum_univ_two] <;>
    norm_num [Matrix.one_apply, Complex.star_def, Complex.conj_I, Complex.I_mul_I]

end Coelestis.ManyBody
