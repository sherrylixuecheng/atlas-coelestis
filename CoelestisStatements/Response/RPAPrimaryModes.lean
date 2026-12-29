import CoelestisStatements.Response.RPACasidaAlgebraicMultiplicity
import CoelestisStatements.Response.RPASemidefiniteSpectrum
import CoelestisStatements.Response.RPAZeroModes
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # RS-09 · Primary spaces of the complexified RPA matrix

For finite real input blocks with positive-definite difference block and
symmetric sum block, every nonzero primary space of the actual complexified
RPA matrix equals its ordinary eigenspace. This follows by equating its
algebraic and geometric multiplicities through the Hermitian Casida matrix.
The zero primary space is the kernel of the square, and the RPA operator maps
it onto the ordinary zero eigenspace. These two properties characterize size-two
zero Jordan blocks whenever zero modes exist. Real signed frequencies under
semidefinite stability are proved separately. -/

set_option autoImplicit false

open Matrix Module.End
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Away from zero, generalized RPA eigenvectors are ordinary eigenvectors. -/
theorem rpa_complex_nonzero_primary_eq_eigenspace
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (hP : (A + B).IsSymm)
    (ω : ℂ) (hω : ω ≠ 0) :
    let f := ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin
    maxGenEigenspace f ω = eigenspace f ω := by
  sorry

/-- Over the complex scalars, the zero primary space stabilizes at the square
and the RPA operator takes it onto the ordinary zero eigenspace. -/
theorem rpa_complex_zero_primary_and_lift
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (hP : (A + B).IsSymm) :
    let f := ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin
    maxGenEigenspace f 0 = genEigenspace f 0 2 ∧
      ∀ u ∈ eigenspace f 0, ∃ v ∈ genEigenspace f 0 2, f v = u := by
  sorry

end Coelestis.Response
