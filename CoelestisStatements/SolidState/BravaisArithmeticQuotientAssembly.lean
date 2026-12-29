import CoelestisStatements.SolidState.BravaisActualArithmeticClassificationAssembly
import CoelestisStatements.SolidState.OrthorhombicStandardModelRealizationAssembly
import CoelestisStatements.SolidState.CubicRepresentativeModelAlignmentAssembly
import CoelestisStatements.SolidState.MonoclinicRepresentativeModelAlignmentAssembly

/-!
# The fourteen actual Bravais arithmetic classes (SS-11)

Exact P, I, F, C and R representatives show that every symbol of the
actual arithmetic classifier is attained. The quotient of actual
rank-three lattice bases by arithmetic conjugacy is consequently in
bijection with the fourteen standard Bravais symbols.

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
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- Each of the fourteen actual arithmetic types has a rank-three lattice
whose full holohedry and centring satisfy its classification predicate. -/
theorem actual_bravais_type_realized (t : BravaisConventionalType) :
    ∃ b : Basis3, ActualBravaisType (Submodule.span ℤ (Set.range b)) t := by
  sorry

/-- Actual rank-three lattices have exactly fourteen arithmetic conjugacy classes.
Both physical arithmetic equivalence and its expression by unimodular integral
conjugacy of the full holohedries induce this same quotient. -/
theorem actual_bravais_arithmetic_quotient_equiv :
    ∃ r : Setoid Basis3,
      (∀ (b c : Basis3), r.r b c ↔
        ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c))) ∧
      (∀ (b c : Basis3), r.r b c ↔
        ∃ M : Z3, IsUnit M.det ∧
          (fun R : M3 => cpgCast M * R * (cpgCast M)⁻¹) '' primitiveBasisHolohedry b =
            primitiveBasisHolohedry c) ∧
      Nonempty (Quotient r ≃ BravaisConventionalType) ∧ Nat.card (Quotient r) = 14 := by
  sorry

end Coelestis.SolidState
