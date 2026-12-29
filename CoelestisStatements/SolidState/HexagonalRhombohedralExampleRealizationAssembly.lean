import CoelestisStatements.SolidState.IntegralGramLatticeRealizationAssembly
import CoelestisStatements.SolidState.BravaisConventionalExhaustionAssembly
import CoelestisStatements.SolidState.PrimitiveRhombohedralHolohedry

/-!
# Actual primitive hexagonal and R-centred rhombohedral examples (SS-11)

The positive-definite primitive hexagonal and rhombohedral Gram matrices
realize actual rank-three lattices. Their verified integral stabilizer
tables transfer to 24 and 12 actual isometries. The corresponding
conventional-cell theorems supply the exact primitive hexagonal and
R-centred trigonal point sets of the examples.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)

/-- A genuine primitive hexagonal Bravais lattice with the full order-24 holohedry. -/
theorem primitive_hexagonal_actual_example :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram b (primitiveHexagonalGram 1 1) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24 ∧
      ConventionalCellRealization b .hexagonal := by
  sorry

/-- A genuine R-centred rhombohedral Bravais lattice away from all three cubic
enhancement ratios, with the full order-12 holohedry. -/
theorem rhombohedral_centered_actual_example :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram b (primitiveRhombohedralGram 3 1) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12 ∧
      ConventionalCellRealization b .rhombohedral := by
  sorry

end Coelestis.SolidState
