import CoelestisStatements.SolidState.ConventionalFrameHolohedryAssembly
import CoelestisStatements.SolidState.TetragonalConventionalCellAssembly
import CoelestisStatements.SolidState.AxialArithmeticCenteringAssembly
import CoelestisStatements.SolidState.PrimitiveTetragonalHolohedry

/-!
# Actual tetragonal arithmetic classification (SS-11)

A square basal conventional pair and its perpendicular axis give normalized
lattice coordinates for every actual order-sixteen lattice. Independent
coordinate signs and the exchange of the basal coordinates preserve both
possible grids and the actual metric. Their sixteen lifts exhaust the
holohedry, aligning the full `4/mmm` table in precisely the frame used to
describe centring. The axial projection invariant separates P and I.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Parity" => (Fin 3 → Fin 2)

/-- Primitive tetragonal centring when false and body centring when true. -/
def tetragonalArithmeticOffsets (body : Bool) : Set Parity :=
  if body then {0, ![1, 1, 1]} else {0}

/-- An actual normalized tetragonal lattice and its complete `4/mmm` action. -/
def ActualTetragonalArithmeticModel (L : Submodule ℤ E3) (body : Bool) : Prop :=
  ∃ F : V3 ≃ₗ[ℝ] E3, F '' orthoNormalizedGrid (tetragonalArithmeticOffsets body) = (L : Set E3) ∧
    conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 14) = actualLatticeActions L

/-- An exact P or I grid with square basal Gram and order sixteen carries
the full standard tetragonal action in its given coordinates. -/
theorem tetragonal_arithmetic_model_of_conventional_frame (L : Submodule ℤ E3)
    (F : V3 ≃ₗ[ℝ] E3) (body : Bool) (A C : ℝ)
    (hGram : ∀ x y : V3, ⟪F x, F y⟫ = A * (x 0 * y 0 + x 1 * y 1) + C * (x 2 * y 2))
    (hGrid : F '' orthoNormalizedGrid (tetragonalArithmeticOffsets body) = (L : Set E3))
    (hCard : Nat.card (LatticeIsometry L) = 16) :
    ActualTetragonalArithmeticModel L body := by
  sorry

/-- Every actual rank-three order-sixteen lattice has a P or I model in a frame
that aligns the entire `4/mmm` group and its conventional point set. -/
theorem actual_tetragonal_arithmetic_model_of_order16 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ∃ body : Bool, ActualTetragonalArithmeticModel (Submodule.span ℤ (Set.range b)) body := by
  sorry

/-- Two actual tetragonal lattices with aligned models are arithmetically
equivalent precisely when both are primitive or both are body-centred. -/
theorem actual_tetragonal_arithmetic_iff_model (L K : Submodule ℤ E3) (i j : Bool)
    (hi : ActualTetragonalArithmeticModel L i) (hj : ActualTetragonalArithmeticModel K j) :
    ActualLatticeArithmeticEquiv L K ↔ i = j := by
  sorry

/-- The primitive/body-centred arithmetic label of an actual order-sixteen lattice
is unique. -/
theorem actual_tetragonal_arithmetic_model_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ∃! k : Bool, ActualTetragonalArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  sorry

end Coelestis.SolidState
