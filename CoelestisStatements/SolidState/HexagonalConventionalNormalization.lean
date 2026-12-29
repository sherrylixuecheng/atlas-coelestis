import CoelestisStatements.SolidState.HexagonalTrigonalCentering

/-!
# Sixfold rotations normalize a discrete hexagonal lattice (SS-11)

Coordinates use a basal pair of unit vectors meeting at 120 degrees and a
perpendicular axis. Sixfold symmetry splits every point into pure basal and
axial translations. A shortest basal translation and its 60-degree rotate
then generate the basal lattice by nearest-integer rounding. The axial
subgroup has a positive generator. This yields a primitive hexagonal cell
without assuming a normalized integer grid or pure translation periods.

The Bravais-type terminology is recorded in the catalogue bibliography under
`bravais1850systemes`. The crystallographic point-group conventions use Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Applying the sixty-degree rotation to the displacement between a lattice point and its
rotate gives the negative basal component. The axial component is the remaining lattice point. -/
theorem hex_sixfold_pure_components (N : AddSubgroup (ℝ × ℝ × ℝ))
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (x - y, x, z) ∈ N)
    (x y z : ℝ) (hp : (x, y, z) ∈ N) : (x, y, 0) ∈ N ∧ (0, 0, z) ∈ N := by
  sorry

/-- In a sixfold frame, a nonzero shortest basal vector, its sixty-degree rotate,
and a positive axial period give all lattice points with independent integer coefficients. -/
theorem hex_sixfold_real_conventional_cell (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (x - y, x, z) ∈ N) :
    ∃ u v c : ℝ, 0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧
      ∀ x y z : ℝ, (x, y, z) ∈ N ↔ ∃ i j k : ℤ,
        x = i * u + j * (u - v) ∧ y = i * v + j * u ∧ z = c * k := by
  sorry

end Coelestis.SolidState
