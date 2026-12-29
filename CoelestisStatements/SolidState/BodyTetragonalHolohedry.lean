import CoelestisStatements.SolidState.CenteredCubicHolohedry
import CoelestisStatements.SolidState.PrimitiveTetragonalHolohedry

/-!
# SS-56 · Full metric stabilizer of a body-centred tetragonal lattice

In doubled conventional coordinates the body-centred tetragonal lattice
has the common-parity lattice of BCC; only the diagonal metric changes.
Normalize the basal squared length to one and let `t = c²/a² > 0`.
The primitive basis is the same doubled basis as in SS-55.

For generic `t`, twice the conventional conjugate of an integral symmetry
is integral. The axial equations for this matrix and its inverse, together
with parity, force preservation of the axial line. Parity then makes the
conventional conjugate integral and SS-49 identifies it. At `t=1` and
`t=2` a primitive Gram change of basis identifies the cubic enhancements.

This treats the full lattice metric and places no constraint on a chosen
neighbour list. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Gram in the doubled BCT primitive basis at normalized squared axial ratio `t`. -/
noncomputable def bodyTetragonalGram (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (cpgCast (centeredCubicBasisTwice false))ᵀ * Matrix.diagonal ![1, 1, t] *
    cpgCast (centeredCubicBasisTwice false)

/-- The integer change of primitive basis from cubic FCC to BCT coordinates at `t = 2`. -/
def bodyTetragonalFccBasis : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, -1, -1; -1, 0, 0; -1, -1, 0]

/-- At either cubic ratio, read a BCT matrix in the matching centered cubic primitive basis. -/
def bodyTetragonalCubicCoordinates (fcc : Bool) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  if fcc then !![0, -1, 0; 0, 1, -1; -1, 0, 1] * M * bodyTetragonalFccBasis else M

/-- Away from the two cubic ratios the full stabilizer is the tetragonal sixteen-matrix table. -/
theorem body_tetragonal_gram_stabilizer (t : ℝ) (ht : 0 < t) (hBcc : t ≠ 1) (hFcc : t ≠ 2)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t ↔
      ∃ p : Bool × (Fin 3 → Bool),
        M = centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix p) := by
  sorry

/-- The special metrics identify with the full BCC and FCC stabilizers in their primitive bases. -/
theorem body_tetragonal_gram_cubic (fcc : Bool) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    let G := bodyTetragonalGram (if fcc then 2 else 1)
    let Q := bodyTetragonalCubicCoordinates fcc M
    (cpgCast M)ᵀ * G * cpgCast M = G ↔
      ∃ P ∈ cpgHolo false, Q = centeredCubicPrimitiveMatrix fcc P := by
  sorry

/-- The full lattice stabilizer has order 48 precisely at the two cubic ratios, and 16 elsewhere. -/
theorem body_tetragonal_gram_stabilizer_card (t : ℝ) (ht : 0 < t) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t} =
        if t = 1 ∨ t = 2 then 48 else 16 := by
  sorry

end Coelestis.SolidState
