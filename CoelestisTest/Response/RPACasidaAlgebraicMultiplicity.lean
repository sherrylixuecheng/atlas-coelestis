import Coelestis.Response.RPACasidaAlgebraicMultiplicity

/-! # RS-09 · Algebraic multiplicities in a mixed zero and nonzero system

The difference block is I and the sum block is diag(0,4). The actual
complexified RPA matrix has algebraic multiplicities 2, 1, and 1 at
frequencies 0, 2, and −2, respectively. -/

set_option autoImplicit false

open Matrix Polynomial Coelestis.Response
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

private theorem casida_levels : QM.ManyBody.casidaMatrix A B = diagonal levels := by
  simp [QM.ManyBody.casidaMatrix, difference_one, sum_levels, CFC.sqrt_one]

private theorem casida_poly :
    ((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).charpoly =
      ((X - C (0 : ℂ)) * (X - C 4)) := by
  rw [casida_levels, Matrix.diagonal_map Complex.ofReal_zero, Matrix.charpoly_diagonal,
    Fin.prod_univ_two]
  norm_num [levels]

/-- The actual characteristic polynomial factors with a double zero and two
distinct simple nonzero frequencies. -/
example : ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly =
    X ^ 2 * ((X - C 2) * (X - C (-2))) := by
  rw [rpa_complex_charpoly_eq_casida_comp_sq A B stableDifference, casida_poly,
    Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.C_comp, Polynomial.C_0, sub_zero]
  have hFour : C (4 : ℂ) = C (2 : ℂ) ^ 2 := by rw [← map_pow]; norm_num
  rw [hFour, map_neg]
  ring

private theorem casida_multiplicities (ω : ℂ) :
    (((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity ω =
      (if ω = 0 then 1 else 0) + (if ω = 4 then 1 else 0) := by
  classical
  rw [casida_poly,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]

/-- Check the multiplicity law on both the zero and paired signed sectors. -/
example :
    (((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity 0 = 2 ∧
    (((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity 2 = 1 ∧
    (((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity (-2) = 1 := by
  classical
  simp only [rpa_complex_rootMultiplicity A B stableDifference, casida_multiplicities]
  norm_num

end CoelestisTest.Response
