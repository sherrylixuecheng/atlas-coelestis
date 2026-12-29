import CoelestisStatements.SolidState.CubicHolohedryConventionalCell

/-!
# Order-24 lattice holohedry is hexagonal (SS-11)

A lattice contains the negative of each of its points, so its holohedry contains
central inversion. For order 24, this leaves `m-3` and `6/mmm` in the point-group
table. In an `m-3` frame, coordinate reflections and the axis cycle give one of
the conventional cubic grids. All three grids also admit an axis swap missing
from `m-3`, so that table group cannot be a full lattice holohedry.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The crystallographic point group `m-3` cannot be the full isometry group of a rank-three
lattice. The lattice would also admit a coordinate swap missing from this representative. -/
theorem lattice_holohedry_excludes_cubic_m_minus_three (b : Module.Basis (Fin 3) ℝ E3) :
    ¬ CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 28) := by
  sorry

/-- A rank-three lattice with 24 isometries has the hexagonal holohedry `6/mmm`. -/
theorem hexagonal_holohedry_of_lattice_isometry_card (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 26) := by
  sorry

end Coelestis.SolidState
