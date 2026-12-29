import CoelestisStatements.SolidState.PrimitiveCubicHolohedry
import CoelestisStatements.SolidState.PrimitiveRhombohedralHolohedry

/-!
# SS-55 · Exact centered cubic stabilizers in the rhombohedral primitive coordinates

The two nonzero exceptional rhombohedral ratios are `−1/3` (BCC) and
`1/2` (FCC). Here the Boolean selects FCC when true and BCC when false.
The columns of the corresponding integer basis matrix are twice the
usual primitive vectors in conventional cubic coordinates. The two
basis matrices multiply to twice the identity.

Conjugating an integral Gram isometry by the basis gives an orthogonal
matrix whose double is integral. The three squares in each column of
that double sum to four, so modulo four all three entries are even.
The resulting integral orthogonal matrix belongs to the SS-51 cubic
table. Conversely every matrix in that table gives an integral
primitive-coordinate matrix by explicit conjugation.

The argument identifies the entire Gram stabilizers, including reflections.
It concerns lattice isometries rather than structure factors or cell
centering enumeration. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Columns are twice the BCC or FCC primitive vectors in unit conventional coordinates. -/
def centeredCubicBasisTwice (fcc : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if fcc then !![0, 1, 1; 1, 0, 1; 1, 1, 0]
  else !![-1, 1, 1; 1, -1, 1; 1, 1, -1]

/-- The two exceptional Gram forms, with common diagonal squared length A. -/
noncomputable def centeredCubicGram (fcc : Bool) (A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  primitiveRhombohedralGram A (if fcc then A / 2 else -(A / 3))

/-- Pull back a conventional cubic operation to the centered primitive basis.
On the cubic table every numerator is even, so division is exact. -/
def centeredCubicPrimitiveMatrix (fcc : Bool) (P : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (centeredCubicBasisTwice (!fcc) * P * centeredCubicBasisTwice fcc) i j / 2

/-- At either nonzero exceptional ratio and any positive squared scale,
the full integral stabilizer is the pullback of the conventional cubic table. -/
theorem centered_cubic_gram_stabilizer (fcc : Bool) (A : ℝ) (hA : 0 < A)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M = centeredCubicGram fcc A ↔
      ∃ P ∈ cpgHolo false, M = centeredCubicPrimitiveMatrix fcc P := by
  sorry

/-- The complete centered cubic integral Gram stabilizer has order 48
for each of the two nonzero exceptional rhombohedral ratios. -/
theorem centered_cubic_gram_stabilizer_card (fcc : Bool) (A : ℝ) (hA : 0 < A) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M = centeredCubicGram fcc A} = 48 := by
  sorry

end Coelestis.SolidState
