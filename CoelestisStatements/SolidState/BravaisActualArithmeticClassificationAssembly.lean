import CoelestisStatements.SolidState.BravaisExactRepresentativeAssembly
import CoelestisStatements.SolidState.OrthorhombicActualArithmeticClassificationAssembly
import CoelestisStatements.SolidState.MonoclinicActualArithmeticClassificationAssembly
import CoelestisStatements.SolidState.TetragonalActualArithmeticClassificationAssembly
import CoelestisStatements.SolidState.CubicActualArithmeticClassificationAssembly
import CoelestisStatements.SolidState.HexagonalSameTypeArithmeticAssembly
import CoelestisStatements.SolidState.RhombohedralSameTypeArithmeticAssembly

/-!
# Actual three-dimensional Bravais arithmetic classification (SS-11)

Each rank-three lattice has a unique standard Bravais symbol. The full
linear holohedry order determines its lattice system. Where a system
has several centring types, the exact conventional lattice and its full
normalized group determine the symbol within that system. Two actual
Euclidean lattices are arithmetic equivalent precisely when their
symbols agree. In primitive integer bases this is unimodular integral
conjugacy of the full holohedry tables.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- The actual Bravais symbol of a physical lattice is specified by its holohedry order
and, in systems with several symbols, by its canonical conventional centring. -/
def ActualBravaisType (L : Submodule ℤ E3) (t : BravaisConventionalType) : Prop :=
  Nat.card (LatticeIsometry L) = t.system.holohedryOrder ∧
    match t with
    | .aP | .hR | .hP => True
    | .mP => ActualMonoclinicArithmeticModel L false
    | .mC => ActualMonoclinicArithmeticModel L true
    | .oP => ActualOrthorhombicArithmeticModel L 0
    | .oI => ActualOrthorhombicArithmeticModel L 1
    | .oF => ActualOrthorhombicArithmeticModel L 2
    | .oC => ActualOrthorhombicArithmeticModel L 3
    | .tP => ActualTetragonalArithmeticModel L false
    | .tI => ActualTetragonalArithmeticModel L true
    | .cP => CubicConventionalCentering L orthoP
    | .cI => CubicConventionalCentering L orthoI
    | .cF => CubicConventionalCentering L orthoF

/-- Two actual Euclidean lattices are arithmetically equivalent exactly when their
standard Bravais symbols agree. -/
theorem actual_bravais_arithmetic_equiv_iff_type (b c : Basis3)
    (s t : BravaisConventionalType)
    (hs : ActualBravaisType (Submodule.span ℤ (Set.range b)) s)
    (ht : ActualBravaisType (Submodule.span ℤ (Set.range c)) t) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) ↔
      s = t := by
  sorry

/-- Every actual rank-three Euclidean lattice has a unique standard Bravais symbol. -/
theorem actual_bravais_type_existsUnique (b : Basis3) :
    ∃! t : BravaisConventionalType, ActualBravaisType (Submodule.span ℤ (Set.range b)) t := by
  sorry

/-- The fourteen-symbol classifier on actual lattices is exact for arithmetic conjugacy. -/
theorem actual_bravais_arithmetic_classifier :
    ∃ classify : Basis3 → BravaisConventionalType,
      (∀ (b : Basis3), ActualBravaisType (Submodule.span ℤ (Set.range b)) (classify b)) ∧
      ∀ (b c : Basis3),
        ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) ↔
          classify b = classify c := by
  sorry

end Coelestis.SolidState
