import CoelestisStatements.SolidState.IntegralGramLatticeRealizationAssembly
import CoelestisStatements.SolidState.TriclinicIndependentHolohedry
import CoelestisStatements.SolidState.MonoclinicIndependentHolohedry
import CoelestisStatements.SolidState.OrthorhombicArithmeticCenteringAssembly

/-!
# Actual triclinic and monoclinic Bravais examples (SS-11)

The positive-definite rationally independent Gram families from SS-52 and
SS-53 supply an actual triclinic lattice, a primitive monoclinic lattice, and a
base-centred monoclinic lattice. The integral Gram stabilizers transfer to the
actual lattices and yield exactly two or four isometries. The two monoclinic
models are placed in the same conventional frame: the centred primitive basis
is the specified half-diagonal reindexing, and its integer span is exactly
the conventional translations together with the mixed basal–axial half-offset.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Parity" => (Fin 3 → Fin 2)

/-- There is an actual primitive triclinic lattice with only identity and inversion,
realizing a rationally independent positive-definite triclinic Gram form. -/
theorem triclinic_primitive_actual_example :
    ∃ (t : ℝ) (b : Module.Basis (Fin 3) ℝ E3),
      LinearIndependent ℚ (fun i : Fin 6 => t ^ (i : ℕ)) ∧
      RealBasisHasGram b (triclinicGram fun i : Fin 6 => t ^ (i : ℕ)) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2 ∧
      (∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ orthoNormalizedGrid ({0} : Set Parity)) := by
  sorry

/-- The primitive and base-centred monoclinic Gram models occur as actual order-four
lattices. The exact point sets in their common conventional frame exhibit P and C
centring, including the mixed basal–axial C offset. -/
theorem monoclinic_primitive_centered_actual_examples :
    ∃ (g : Fin 4 → ℝ) (b c : Module.Basis (Fin 3) ℝ E3),
      LinearIndependent ℚ g ∧
      RealBasisHasGram b (monoclinicGram g) ∧ RealBasisHasGram c (monoclinicCenteredGram g) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4 ∧ Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 4 ∧
      (∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ orthoNormalizedGrid ({0} : Set Parity)) ∧
      (∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range c) ↔
        x ∈ orthoNormalizedGrid ({0, ![1,0,1]} : Set Parity)) := by
  sorry

end Coelestis.SolidState
