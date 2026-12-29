import CoelestisStatements.SolidState.OrthorhombicActualArithmeticClassificationAssembly

/-!
# Realization of all four actual orthorhombic arithmetic labels (SS-11)

The explicit orthorhombic examples with axial periods one, three, and nine
have the diagonal sign group in their physical Cartesian coordinates.
Passing to units of those periods commutes with every sign change.
Consequently each of these explicit lattices supplies the corresponding
canonical arithmetic model, with its index fixed as P, I, F or C.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Each of the four canonical arithmetic models has an actual lattice
representative with exactly eight isometries. -/
theorem actual_orthorhombic_arithmetic_model_realized (k : Fin 4) :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8 ∧
      ActualOrthorhombicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  sorry

end Coelestis.SolidState
