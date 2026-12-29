import CoelestisStatements.SolidState.IntegralArithmeticConjugacyAssembly
import CoelestisStatements.SolidState.RhombohedralConventionalCellAssembly
import CoelestisStatements.SolidState.CenteredCubicHolohedry

/-!
# Actual rhombohedral same-type arithmetic equivalence (SS-11)

The two oriented R-centred hexagonal presentations give primitive three-axis
rhombohedral bases by the existing integer reindexing. The corresponding
Gram has equal diagonal and equal off-diagonal entries. Its three cubic
enhancement ratios would give forty-eight isometries, so a genuine
order-twelve lattice avoids them. The full integral Gram table is then
independent of both metric parameters, proving same-type arithmetic
equivalence for any two actual order-twelve lattices.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Any two actual rank-three lattices with twelve isometries have the same
R-centred rhombohedral arithmetic type. -/
theorem rhombohedral_same_arithmetic_type (b c : Basis3)
    (hb : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12)
    (hc : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 12) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  sorry

end Coelestis.SolidState
