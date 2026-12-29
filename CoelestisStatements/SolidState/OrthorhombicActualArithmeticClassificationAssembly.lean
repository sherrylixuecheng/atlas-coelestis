import CoelestisStatements.SolidState.ConventionalMatrixFrameAlignmentAssembly
import CoelestisStatements.SolidState.OrthorhombicConventionalCellAssembly
import CoelestisStatements.SolidState.OrthorhombicConverseRealizationAssembly

/-!
# Actual orthorhombic arithmetic classification (SS-11)

The full Cartesian `mmm` table is the diagonal sign group. Normalizing a
physical conventional frame by its three primitive periods preserves this
group because diagonal coordinate scalings commute with all sign changes.
Any base-centred orientation can then be put into the standard C
presentation by cycling the axes. The four canonical point sets give
exactly the four orthorhombic arithmetic types for actual lattices.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Parity" => (Fin 3 → Fin 2)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- A physical normalized orthorhombic model with the complete diagonal sign action.
Indices 0, 1, 2 and 3 are the standard P, I, F and C representatives. -/
def ActualOrthorhombicArithmeticModel (L : Submodule ℤ E3) (k : Fin 4) : Prop :=
  ∃ F : V3 ≃ₗ[ℝ] E3, F '' orthoNormalizedGrid (orthoStandardCenters k) = (L : Set E3) ∧
    conjugatedLatticeAction F '' Set.range orthoSign = actualLatticeActions L

/-- Every actual lattice of holohedry order eight has a fully aligned canonical
orthorhombic arithmetic model. The full action is aligned in the same frame
that specifies its conventional lattice points. -/
theorem actual_orthorhombic_arithmetic_model_of_order8 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃ k : Fin 4, ActualOrthorhombicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  sorry

/-- Two actual orthorhombic lattices in canonical arithmetic models are
arithmetically equivalent precisely when their four centring labels agree. -/
theorem actual_orthorhombic_arithmetic_iff_model (L K : Submodule ℤ E3) (i j : Fin 4)
    (hL : ActualOrthorhombicArithmeticModel L i) (hK : ActualOrthorhombicArithmeticModel K j) :
    ActualLatticeArithmeticEquiv L K ↔ i = j := by
  sorry

/-- The canonical arithmetic label of an actual order-eight lattice is unique. -/
theorem actual_orthorhombic_arithmetic_model_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃! k : Fin 4, ActualOrthorhombicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  sorry

end Coelestis.SolidState
