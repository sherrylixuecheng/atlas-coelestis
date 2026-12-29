import CoelestisStatements.SolidState.CubicHolohedryConventionalCell

/-!
# Primitive triclinic cell from an actual order-two lattice holohedry (SS-11)

Every lattice admits central inversion. If the full holohedry has order two,
this selects the crystallographic class `-1`, whose conjugacy representative
consists of the identity and inversion. The supplied lattice basis is already
primitive; membership is exactly integral combination of its three vectors.

Catalogue bibliography: `bravais1850systemes` and Hahn, *International
Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- An actual lattice with two isometries has point-group class `-1` and its original
basis gives exact primitive triclinic coordinates. -/
theorem triclinic_conventional_cell_of_order2 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 1) ∧
      ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ n : Fin 3 → ℤ, x = ∑ i, n i • b i := by
  sorry

end Coelestis.SolidState
