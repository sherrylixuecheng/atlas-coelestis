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

/-- The particle/hole exchange pair as named matrices, so the headline theorems can be applied. -/
private noncomputable def exchangeU : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 0, 0]

private noncomputable def exchangeV : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private theorem exchange_hyps :
    exchangeU.det = 0 ∧ exchangeU * exchangeUᴴ + exchangeV * exchangeVᴴ = 1 ∧
      exchangeU * exchangeVᵀ + exchangeV * exchangeUᵀ = 0 := by
  unfold exchangeU exchangeV
  refine ⟨by simp [Matrix.det_fin_two], ?_, ?_⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Fin.sum_univ_two] <;>
    norm_num [Matrix.one_apply, Complex.star_def, Complex.conj_I, Complex.I_mul_I]

/-- Known answer: the exchange block `U` has a nonzero entry, so it is not the all-hole case. -/
example : exchangeU 0 1 = Complex.I := by
  simp [exchangeU]

/-- MB-29 applied to the nonzero singular pair: the mixed contraction vanishes. -/
example : exchangeV * exchangeUᵀ = 0 :=
  blochMessiah_twoMode_mixed_zero exchangeU exchangeV exchange_hyps.1 exchange_hyps.2.2

/-- MB-29 applied to the nonzero singular pair: a two-mode Bloch–Messiah factorization exists. -/
example : ∃ C D P : Matrix (Fin 2) (Fin 2) ℂ,
    C * Cᴴ = 1 ∧ D * Dᴴ = 1 ∧ (P = 0 ∨ P = !![1, 0; 0, 0]) ∧
      exchangeU = C * P * D ∧ exchangeV = C * (1 - P) * Dᴴᵀ :=
  blochMessiah_twoMode_of_singular exchangeU exchangeV
    exchange_hyps.1 exchange_hyps.2.1 exchange_hyps.2.2

end Coelestis.ManyBody
