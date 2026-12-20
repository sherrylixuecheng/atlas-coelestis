import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The Wigner–Seitz cell is a fundamental domain of a lattice (SS-42)

**Theory.** The Wigner–Seitz cell of a Bravais lattice `L` is the set of points that are at least
as close to the lattice point `0` as to any other lattice point (the Voronoi cell of `0`). Its
lattice translates tile space: every point has a lattice translate in the closed cell, and no two
distinct points of the interior are lattice translates of each other. The cell is compact.

**Setting.** The ambient space is `EuclideanSpace ℝ (Fin n)`. The lattice is
`L = Submodule.span ℤ (Set.range b)` for an `ℝ`-basis `b : Module.Basis (Fin n) ℝ _`, i.e. a
full-rank discrete subgroup of `ℝⁿ` (the convention of `Coelestis.SolidState.SellingReduction`).
The definitions `wignerSeitzCell L` (closed cell: `‖x‖ ≤ ‖x - v‖` for all `v ∈ L`) and
`wignerSeitzOpenCell L` (strict inequality for all `v ∈ L`, `v ≠ 0`) make sense for any
`ℤ`-submodule; the basis is assumed only where discreteness or spanning is used.

**Results.**
* `exists_sub_mem_wignerSeitzCell`: every `x` has a lattice vector `v` with `x - v` in the closed
  cell (`v` is a nearest lattice point to `x`).
* `interior_wignerSeitzCell_subset`: the interior of the closed cell lies in the open cell.
* `eq_zero_of_mem_wignerSeitzOpenCell_of_add_mem`: if `x` is in the open cell and `x + v` is in
  the closed cell for a lattice vector `v`, then `v = 0`.
* `eq_of_mem_wignerSeitzOpenCell`, `eq_of_mem_interior_wignerSeitzCell`: two points of the open
  cell (or of the interior of the closed cell) that differ by a lattice vector are equal.
* `wignerSeitzCell_subset_closedBall`, `isClosed_wignerSeitzCell`, `isCompact_wignerSeitzCell`:
  the closed cell lies in the ball of radius `∑ i, ‖b i‖` and is compact.

**Proof sketch.** Existence: the lattice points in the closed ball of radius `‖x‖` about `x` form
a finite set containing `0` (`ZSpan.setFinite_inter`); a minimiser `v` of `‖x - ·‖` on it is a
nearest lattice point, because lattice points outside the ball are farther than `0`. Uniqueness:
`‖x‖ < ‖x + v‖` (open cell, lattice vector `-v`) contradicts `‖x + v‖ ≤ ‖x‖` (closed cell at
`x + v`, lattice vector `v`). Interior: if `‖x‖ = ‖x - v‖` with `v ≠ 0`, the point `x + t v` for small
`t > 0` is strictly closer to `v` than to `0`. Boundedness: `x` is no farther from `0` than from
`ZSpan.floor b x`, and `‖ZSpan.fract b x‖ ≤ ∑ i, ‖b i‖`.

**Assumptions.** Only that `b` is an `ℝ`-basis of `ℝⁿ`.

**Not covered.** Measure-theoretic fundamentality (`MeasureTheory.IsAddFundamentalDomain`, which
needs the boundary to be null); equality of the open cell with the interior; the facts that the
cell is a convex polytope cut out by finitely many (Voronoi-relevant) lattice vectors, that its
volume equals the covolume, and that the first Brillouin zone is the Wigner–Seitz cell of the
reciprocal lattice.

Catalogue id: SS-42 (extension of SS-01). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

variable {n : ℕ}

/-- The closed Wigner–Seitz cell of `L`: points at least as close to `0` as to every lattice
point. -/
def wignerSeitzCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - v‖}

/-- The open Wigner–Seitz cell of `L`: points strictly closer to `0` than to every other lattice
point. -/
def wignerSeitzOpenCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ v ∈ L, v ≠ 0 → ‖x‖ < ‖x - v‖}

/-- The open cell lies in the closed cell. -/
theorem wignerSeitzOpenCell_subset (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    wignerSeitzOpenCell L ⊆ wignerSeitzCell L := by
  sorry

/-- **Covering.** Every point of `ℝⁿ` has a lattice translate in the closed Wigner–Seitz cell:
subtracting a nearest lattice point lands in the cell. -/
theorem exists_sub_mem_wignerSeitzCell
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ span ℤ (Set.range b), x - v ∈ wignerSeitzCell (span ℤ (Set.range b)) := by
  sorry

/-- The interior of the closed Wigner–Seitz cell lies in the open cell. -/
theorem interior_wignerSeitzCell_subset (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    interior (wignerSeitzCell L) ⊆ wignerSeitzOpenCell L := by
  sorry

/-- **No overlap.** If `x` is in the open Wigner–Seitz cell and its lattice translate `x + v` is in
the closed cell, then `v = 0`. -/
theorem eq_zero_of_mem_wignerSeitzOpenCell_of_add_mem
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) {x v : EuclideanSpace ℝ (Fin n)}
    (hvL : v ∈ L) (hx : x ∈ wignerSeitzOpenCell L) (hxv : x + v ∈ wignerSeitzCell L) :
    v = 0 := by
  sorry

/-- **No overlap, open cell.** Two points of the open Wigner–Seitz cell that differ by a lattice
vector are equal. -/
theorem eq_of_mem_wignerSeitzOpenCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ wignerSeitzOpenCell L)
    (hy : y ∈ wignerSeitzOpenCell L) (hL : y - x ∈ L) : x = y := by
  sorry

/-- **No overlap, interior.** Two interior points of the closed Wigner–Seitz cell that differ by
a lattice vector are equal. -/
theorem eq_of_mem_interior_wignerSeitzCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior (wignerSeitzCell L))
    (hy : y ∈ interior (wignerSeitzCell L)) (hL : y - x ∈ L) : x = y := by
  sorry

/-- **Boundedness.** The closed Wigner–Seitz cell lies in the closed ball of radius
`∑ i, ‖b i‖` about `0`. -/
theorem wignerSeitzCell_subset_closedBall
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    wignerSeitzCell (span ℤ (Set.range b)) ⊆ Metric.closedBall 0 (∑ i, ‖b i‖) := by
  sorry

/-- The closed Wigner–Seitz cell is closed. -/
theorem isClosed_wignerSeitzCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    IsClosed (wignerSeitzCell L) := by
  sorry

/-- **Compactness.** The closed Wigner–Seitz cell is compact. -/
theorem isCompact_wignerSeitzCell (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    IsCompact (wignerSeitzCell (span ℤ (Set.range b))) := by
  sorry

end Coelestis.SolidState
