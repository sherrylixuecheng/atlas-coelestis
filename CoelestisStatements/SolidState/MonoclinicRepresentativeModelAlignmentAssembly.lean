import CoelestisStatements.SolidState.MonoclinicActualArithmeticClassificationAssembly
import CoelestisStatements.SolidState.TriclinicMonoclinicExampleRealizationAssembly

/-!
# Exact monoclinic examples in the canonical arithmetic frames (SS-11)

The common conventional frame of the primitive and base-centred examples
has the verified rationally independent monoclinic Gram form. Its four
integral Gram symmetries are coordinate signs in the standard `2/m`
table. They preserve both exact grids, and their lifts exhaust the physical
order-four groups.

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

/-- The exact monoclinic examples realize both classified types in their
canonical conventional arithmetic frames. -/
theorem monoclinic_arithmetic_labels_realized (base : Bool) :
    ∃ b : Basis3, Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4 ∧
      ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) base := by
  sorry

end Coelestis.SolidState
