import CoelestisStatements.SolidState.IntegralGramLatticeRealizationAssembly
import CoelestisStatements.SolidState.CubicCenteringSimilarity
import CoelestisStatements.SolidState.BodyTetragonalHolohedry

/-!
# Actual tetragonal and centred cubic Bravais examples (SS-11)

The conventional body- and face-centred primitive basis matrices give exact
doubled coordinate grids by integer parity. Their integer spans are carried
to real lattices whose Gram stabilizers are the verified native tables.
The same doubled body-centred grid with squared axial ratio three supplies
an actual body-centred tetragonal lattice, alongside the primitive square
tetragonal lattice. The unit diagonal metric gives the two centred cubic
lattices.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)
local notation "I3" => (Fin 3 → ℤ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Triple" => (ℝ × ℝ × ℝ)

/-- The conventional cubic coordinate triple, indexed by the three axes. -/
def cubicIndexedPoint (x : Triple) : V3 :=
  ![x.1, x.2.1, x.2.2]

/-- Both cubic centred types occur as exact conventional grids with 48 actual isometries.
The Boolean selects FCC when true and BCC when false. -/
theorem centered_cubic_actual_example (fcc : Bool) :
    ∃ d b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram d 1 ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48 ∧
      ∀ p : Triple, d.equivFun.symm (cubicIndexedPoint p) ∈ Submodule.span ℤ (Set.range b) ↔
        p ∈ cubicDoubledGrid (if fcc then orthoF else orthoI) := by
  sorry

/-- The primitive and body-centred tetragonal grids at squared axial ratio three
are exact order-sixteen lattice examples in the same orthogonal basis. -/
theorem tetragonal_primitive_body_actual_examples :
    ∃ d b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram d (Matrix.diagonal (![1,1,3] : V3)) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range d))) = 16 ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16 ∧
      (∀ x : V3, d.equivFun.symm x ∈ Submodule.span ℤ (Set.range d) ↔
        ∃ z : I3, x = fun i => (z i : ℝ)) ∧
      (∀ p : Triple, d.equivFun.symm (cubicIndexedPoint p) ∈ Submodule.span ℤ (Set.range b) ↔
        p ∈ cubicDoubledGrid orthoI) := by
  sorry

end Coelestis.SolidState
