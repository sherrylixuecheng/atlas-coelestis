import CoelestisStatements.Response.RPAStability
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # RS-09 · Algebraic multiplicities of finite RPA frequencies

For real finite RPA blocks with positive-definite difference block, the
Casida similarity yields the characteristic polynomial of the actual RPA
matrix by substituting X² into the actual Casida characteristic polynomial.
A division-free block determinant identity includes the zero frequency and
empty index types. After complexification, factoring at the squared frequency
gives twice the Casida algebraic multiplicity at zero and the same algebraic
multiplicity at every nonzero frequency. Reality of the frequencies and Jordan
form are separate questions. -/

set_option autoImplicit false

open Matrix Polynomial
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The finite real RPA characteristic polynomial is the Casida characteristic
polynomial evaluated at the square of the spectral variable. -/
theorem rpa_charpoly_eq_casida_comp_sq (A B : Matrix m m ℝ)
    (hS : (A - B).PosDef) :
    (QM.ManyBody.rpaMatrix A B).charpoly =
      (QM.ManyBody.casidaMatrix A B).charpoly.comp (X ^ 2) := by
  sorry

/-- The same polynomial identity for the complexified physical matrices. -/
theorem rpa_complex_charpoly_eq_casida_comp_sq (A B : Matrix m m ℝ)
    (hS : (A - B).PosDef) :
    ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly =
      ((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).charpoly.comp (X ^ 2) := by
  sorry

/-- At zero the algebraic multiplicity doubles. At any other complex frequency
it equals that of the squared frequency in the Casida matrix, with both sides
zero off the spectrum. -/
theorem rpa_complex_rootMultiplicity (A B : Matrix m m ℝ)
    (hS : (A - B).PosDef) (ω : ℂ) :
    (((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity ω =
      (if ω = 0 then 2 else 1) *
        (((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity (ω ^ 2) := by
  sorry

end Coelestis.Response
