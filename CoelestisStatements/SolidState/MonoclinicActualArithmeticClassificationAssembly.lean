import CoelestisStatements.SolidState.ConventionalFrameHolohedryAssembly
import CoelestisStatements.SolidState.MonoclinicConventionalCellAssembly
import CoelestisStatements.SolidState.AxialArithmeticCenteringAssembly

/-!
# Actual monoclinic arithmetic classification (SS-11)

The oblique conventional plane and its perpendicular period give coordinates
for every actual order-four lattice. Changing the common basal sign and the
axial sign independently preserves the metric and both possible grids. The
four lifts therefore align the full `2/m` action in the conventional cell
frame. A basal exchange or integer shear identifies the three presentations
of base centring, while axial projection separates the primitive and
base-centred cases.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Parity" => (Fin 3 → Fin 2)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- The primitive or canonical base-centred monoclinic half-grid offsets. -/
def monoclinicArithmeticOffsets (base : Bool) : Set Parity :=
  if base then {0, ![1, 0, 1]} else {0}

/-- An actual monoclinic lattice with its canonical grid and the full `2/m` action
in one normalized conventional frame. -/
def ActualMonoclinicArithmeticModel (L : Submodule ℤ E3) (base : Bool) : Prop :=
  ∃ F : V3 ≃ₗ[ℝ] E3, F '' orthoNormalizedGrid (monoclinicArithmeticOffsets base) = (L : Set E3) ∧
    conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 4) = actualLatticeActions L

/-- An actual order-four lattice has a canonical primitive or base-centred model
in which the entire monoclinic point group acts in the same conventional frame. -/
theorem actual_monoclinic_arithmetic_model_of_order4 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ∃ base : Bool, ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) base := by
  sorry

/-- Canonical actual monoclinic models are arithmetically equivalent precisely when
they are both primitive or both base-centred. -/
theorem actual_monoclinic_arithmetic_iff_model (L K : Submodule ℤ E3) (i j : Bool)
    (hi : ActualMonoclinicArithmeticModel L i) (hj : ActualMonoclinicArithmeticModel K j) :
    ActualLatticeArithmeticEquiv L K ↔ i = j := by
  sorry

/-- The canonical primitive or base-centred label of an actual order-four lattice is unique. -/
theorem actual_monoclinic_arithmetic_model_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ∃! k : Bool, ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  sorry

end Coelestis.SolidState
