import Coelestis.Response.RPASemidefiniteSpectrum

/-! # RS-09 · One zero sector and one positive Casida sector

The difference block is I and the sum block has diagonal entries 0 and 4.
The spectrum of the actual complexified RPA matrix is exactly {0, 2, −2}. -/

set_option autoImplicit false

open Matrix Coelestis.Response
open scoped MatrixOrder

namespace CoelestisTest.Response

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal fun i => if i = 0 then 1 / 2 else 5 / 2

private noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal fun i => if i = 0 then -(1 / 2) else 3 / 2

private def levels (i : Fin 2) : ℝ := if i = 0 then 0 else 4

private theorem difference_one : A - B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]

private theorem sum_levels : A + B = diagonal levels := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B, levels, Matrix.add_apply, Matrix.diagonal_apply]

private theorem stableDifference : (A - B).PosDef := by rw [difference_one]; exact Matrix.PosDef.one

private theorem semidefiniteSum : (A + B).PosSemidef := by
  rw [sum_levels, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [levels]

private theorem casida_levels : QM.ManyBody.casidaMatrix A B = diagonal levels := by
  simp [QM.ManyBody.casidaMatrix, difference_one, sum_levels, CFC.sqrt_one]

/-- The whole complex spectrum includes the singular sector and both
signs of the nonzero square root. -/
example (ω : ℂ) :
    ω ∈ spectrum ℂ ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal) ↔
      ω = 0 ∨ ω = 2 ∨ ω = -2 := by
  have hSpec := (rpa_semidefinite_spectrum_signed_roots A B semidefiniteSum stableDifference ω).1
  rw [hSpec, casida_levels, Matrix.diagonal_map Complex.ofReal_zero, spectrum_diagonal]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      exact sq_eq_zero_iff.mp (by simpa [levels] using hi.symm)
    · right
      have hSquare : ω ^ 2 = (2 : ℂ) ^ 2 := by norm_num [levels] at hi ⊢; exact hi.symm
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hSquare
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num [levels]⟩
    · exact ⟨1, by norm_num [levels]⟩
    · exact ⟨1, by norm_num [levels]⟩

end CoelestisTest.Response
