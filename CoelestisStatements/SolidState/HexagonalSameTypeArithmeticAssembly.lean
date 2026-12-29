import CoelestisStatements.SolidState.IntegralArithmeticConjugacyAssembly
import CoelestisStatements.SolidState.PrimitiveHexagonalConventionalCellAssembly

/-!
# Actual hexagonal same-type arithmetic equivalence (SS-11)

Every lattice with twenty-four isometries admits a primitive hexagonal
conventional cell. Its 120-degree basal pair and perpendicular axis form a
real basis of the actual lattice. The resulting integral Gram stabilizer
is the same for every positive basal and axial length, so any two actual
order-twenty-four lattices are arithmetically equivalent.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- Any two actual rank-three lattices with holohedry order twenty-four have the same
primitive hexagonal arithmetic type. -/
theorem hexagonal_same_arithmetic_type (b c : Basis3)
    (hb : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24)
    (hc : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 24) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  sorry

end Coelestis.SolidState
