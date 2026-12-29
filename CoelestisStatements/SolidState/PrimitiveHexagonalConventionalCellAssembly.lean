import CoelestisStatements.SolidState.HexagonalHolohedryIdentificationAssembly
import CoelestisStatements.SolidState.HexagonalConventionalNormalization

/-!
# Primitive hexagonal conventional cell from an order-24 lattice holohedry (SS-11)

The hexagonal point-group identification supplies a 60-degree rotation in
hexagonal coordinates. The sixfold normalization splits the lattice into its
basal and axial parts and constructs their primitive translation generators.
The resulting conventional basis has equal basal lengths, a 120-degree basal
angle, a positive perpendicular axial length, and independent integer
coordinates for every lattice point.

The Bravais-type terminology is recorded in the catalogue bibliography under
`bravais1850systemes`. The crystallographic point-group conventions use Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- An actual rank-three lattice with 24 isometries has a primitive 120-degree hexagonal
conventional basis. Its lattice points are exactly the integer combinations of the basis. -/
theorem primitive_hexagonal_conventional_cell_of_order24 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24) :
    ∃ p q w : E3, 0 < ⟪p, p⟫ ∧ ⟪q, q⟫ = ⟪p, p⟫ ∧ ⟪p, q⟫ = -(⟪p, p⟫ / 2) ∧
      0 < ⟪w, w⟫ ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧
      ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ i j k : ℤ,
        x = (i : ℝ) • p + (j : ℝ) • q + (k : ℝ) • w := by
  sorry

end Coelestis.SolidState
