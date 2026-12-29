import CoelestisStatements.SolidState.MonoclinicCentering

/-!
# Quarter-turn normalization of an actual discrete lattice (SS-11)

A shortest nonzero basal translation and its quarter-turn rotate generate a
square primitive basal sublattice. Twice any translation has pure basal and
axial parts in the lattice. The normalized half-grid quotient has either no
mixed offset or the body offset: a quarter-turn interchanges the two basal
parities, and the pure basal lattice excludes all nonzero basal-only offsets.

Catalogue bibliography: Bravais (`bravais1850systemes`) for the lattice types
and Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) for the crystallographic conventions.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- A quarter-turn-invariant discrete lattice with nonzero pure basal and axial translations
has a primitive or body-centred conventional square basal grid. -/
theorem tetragonal_quarter_turn_conventional_cell (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x, z) ∈ N) :
    ∃ (u v c : ℝ) (S : Set OrthoParity), 0 < u ^ 2 + v ^ 2 ∧ 0 < c ∧
      (S = orthoP ∨ S = orthoI) ∧
      ∀ x y z : ℝ, (x, y, z) ∈ N ↔ ∃ (i j k : ℤ) (r : OrthoParity), r ∈ S ∧
        x = (i + orthoHalf r.1) * u - (j + orthoHalf r.2.1) * v ∧
        y = (i + orthoHalf r.1) * v + (j + orthoHalf r.2.1) * u ∧
        z = c * (k + orthoHalf r.2.2) := by
  sorry

end Coelestis.SolidState
