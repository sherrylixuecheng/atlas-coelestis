import Mathlib
import CoelestisStatements.SolidState.RhombohedralHexagonalCell

/-!
# SS-11 · Centering in a normalized hexagonal setting

Coordinates are multiplied by three. Pure basal and axial translations
generate the conventional basal cell and the conventional axial period.
Threefold symmetry then permits exactly the primitive cell or the two
orientations of rhombohedral centering. Sixfold symmetry forces the
primitive cell. The tripled grid and the normalized pure sublattices
are hypotheses of this classification.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

abbrev HexTriple := ℤ × ℤ × ℤ

def hexPrimitive : Set HexTriple :=
  {p | 3 ∣ p.1 ∧ 3 ∣ p.2.1 ∧ 3 ∣ p.2.2}

def hexCentered (s : ℤ) : Set HexTriple :=
  {p | 3 ∣ p.1 + s * p.2.2 ∧ 3 ∣ p.2.1 - s * p.2.2}

/-- A sixty-degree rotation sends (x,y) to (x-y,x). With normalized
pure basal and axial translations it excludes centering. -/
theorem hex_sixfold_primitive (L : AddSubgroup HexTriple)
    (hBasal : ∀ x y : ℤ, (x, y, 0) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y)
    (hAxial : ∀ z : ℤ, (0, 0, z) ∈ L ↔ 3 ∣ z)
    (hRot : ∀ x y z : ℤ, (x, y, z) ∈ L → (x - y, x, z) ∈ L) :
    (L : Set HexTriple) = hexPrimitive := by
  sorry

/-- A 120-degree rotation allows primitive or rhombohedral centerings.
A translation at height one generates all nontrivial cosets. -/
theorem hex_threefold_centering (L : AddSubgroup HexTriple)
    (hBasal : ∀ x y : ℤ, (x, y, 0) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y)
    (hAxial : ∀ z : ℤ, (0, 0, z) ∈ L ↔ 3 ∣ z)
    (hRot : ∀ x y z : ℤ, (x, y, z) ∈ L → (-y, x - y, z) ∈ L) :
    (L : Set HexTriple) = hexPrimitive ∨
      (L : Set HexTriple) = hexCentered 1 ∨ (L : Set HexTriple) = hexCentered (-1) := by
  sorry

theorem hex_centered_basis :
    hexCentered 1 = Set.range rhombohedralHexReindex := by
  sorry

end Coelestis.SolidState
