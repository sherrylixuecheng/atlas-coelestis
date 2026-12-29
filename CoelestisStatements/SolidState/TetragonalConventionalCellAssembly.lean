import CoelestisStatements.SolidState.CubicHolohedryConventionalCell
import CoelestisStatements.SolidState.TetragonalConventionalNormalizationAssembly

/-!
# Primitive or body-centred tetragonal cell from an order-16 holohedry (SS-11)

Among the crystallographic point-group representatives, order 16 selects
`4/mmm`. Its basal quarter-turn gives the discrete lattice a primitive
square basal subgroup. In this square and along the perpendicular primitive
axis the doubled projection argument and centring quotient leave P or I.

Catalogue bibliography: `bravais1850systemes` for the Bravais types and
Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) for the crystallographic point-group conventions.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A rank-three lattice with 16 isometries has a square basal conventional pair, a positive
perpendicular axial period, and exactly the points of a primitive or body-centred cell. -/
theorem tetragonal_conventional_cell_of_order16 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ∃ (p q w : E3) (S : Set OrthoParity),
      0 < ⟪p, p⟫ ∧ ⟪q, q⟫ = ⟪p, p⟫ ∧ ⟪p, q⟫ = 0 ∧
      0 < ⟪w, w⟫ ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧ (S = orthoP ∨ S = orthoI) ∧
      ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ (i j k : ℤ) (r : OrthoParity), r ∈ S ∧
          x = ((i : ℝ) + orthoHalf r.1) • p + ((j : ℝ) + orthoHalf r.2.1) • q +
            ((k : ℝ) + orthoHalf r.2.2) • w := by
  sorry

end Coelestis.SolidState
