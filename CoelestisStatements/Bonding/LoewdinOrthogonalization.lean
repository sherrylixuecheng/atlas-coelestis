import Mathlib.Analysis.Matrix.Order

/-!
# CB-14 · Löwdin symmetric orthogonalization as a least-squares minimizer

The columns of a finite real or complex matrix `A` give the original orbitals in
orthonormal coordinates. Assume the Gram matrix `S = Aᴴ * A` is positive definite,
so the columns are linearly independent. The Löwdin frame is `U = A * (S^(1/2))⁻¹`.
Its Gram matrix is the identity, and it uniquely minimizes the summed squared
column distances from `A` among all frames with identity Gram matrix.

Write `H = S^(1/2)` and `A = U * H`. For an orthonormal competitor `Q`, expanding
the objective and cycling the trace gives the optimality gap
`re tr((Q - U) * H * (Q - U)ᴴ)`. Factoring `H` by its own positive square root
expresses the gap as a sum of squares, with equality only when `Q = U`.

Catalogue id: CB-14. The setting allows rectangular coordinate matrices. Rank-deficient
Gram matrices and infinite-dimensional limits are outside the statement.
-/

open scoped MatrixOrder ComplexOrder
open Matrix

namespace Coelestis.Bonding

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Löwdin frame, obtained by right multiplication by the inverse positive square root. -/
noncomputable def loewdinFrame (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  A * (CFC.sqrt (Aᴴ * A))⁻¹

/-- The sum of squared norms of the corresponding column differences. -/
noncomputable def orbitalDistanceSq (A Q : Matrix m n 𝕜) : ℝ :=
  RCLike.re (((Q - A)ᴴ * (Q - A)).trace)

/-- **(CB-14.1)** The Löwdin frame has orthonormal columns. -/
theorem loewdinFrame_orthonormal (A : Matrix m n 𝕜) (hA : (Aᴴ * A).PosDef) :
    (loewdinFrame A)ᴴ * loewdinFrame A = 1 := by
  sorry

/-- **(CB-14.2)** Every other orthonormal frame has strictly larger squared distance. -/
theorem loewdinFrame_closest (A Q : Matrix m n 𝕜) (hA : (Aᴴ * A).PosDef)
    (hQ : Qᴴ * Q = 1) (hOther : Q ≠ loewdinFrame A) :
    orbitalDistanceSq A (loewdinFrame A) < orbitalDistanceSq A Q := by
  sorry

end Coelestis.Bonding
