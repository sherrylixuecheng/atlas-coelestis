import Coelestis.SolidState.WignerSeitzCell

/-!
# Tests for the Wigner–Seitz cell (SS-42)

* Non-vacuity: for the square lattice `ℤ²` spanned by the standard basis of `ℝ²`, the origin lies
  in the open cell, so the hypotheses of the no-overlap theorems hold together; the covering
  theorem applies at every point.
* Known answers: the closed cell of the zero lattice is all of `ℝ²`; a nonzero lattice vector is
  never in the open cell; for the square lattice the radius bound `∑ i, ‖b i‖` equals `2`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.WignerSeitzCellTest

open Coelestis.SolidState
open Submodule

/-- The standard basis of `ℝ²`, spanning the square lattice `ℤ²`. -/
noncomputable abbrev b2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The origin lies in the open Wigner–Seitz cell of every lattice. -/
theorem zero_mem_wignerSeitzOpenCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ wignerSeitzOpenCell L := by
  intro v _ hv0
  simpa using norm_pos_iff.mpr hv0

/-- Joint witness for the no-overlap theorem: `x = y = 0` in the square lattice. -/
example : (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
  eq_of_mem_wignerSeitzOpenCell (span ℤ (Set.range b2)) (zero_mem_wignerSeitzOpenCell _)
    (zero_mem_wignerSeitzOpenCell _) (by rw [sub_zero]; exact Submodule.zero_mem _)

/-- The covering theorem at an arbitrary point of `ℝ²`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ v ∈ span ℤ (Set.range b2), x - v ∈ wignerSeitzCell (span ℤ (Set.range b2)) :=
  exists_sub_mem_wignerSeitzCell b2 x

/-- Known answer: the closed cell of the zero lattice is the whole space. -/
theorem wignerSeitzCell_bot :
    wignerSeitzCell (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) = Set.univ := by
  ext x
  simp [wignerSeitzCell]

/-- Known answer: the lattice vector `e₀` is not in the open cell, since it is closer to itself
(`‖e₀ - e₀‖ = 0`) than to `0`. -/
theorem basis_not_mem_wignerSeitzOpenCell :
    b2 0 ∉ wignerSeitzOpenCell (span ℤ (Set.range b2)) := by
  intro h
  have hlt := h (b2 0) (Submodule.subset_span (Set.mem_range_self 0)) (b2.ne_zero 0)
  rw [sub_self, norm_zero] at hlt
  exact absurd hlt (not_lt.mpr (norm_nonneg _))

/-- Known answer: for the square lattice the radius bound is `‖e₀‖ + ‖e₁‖ = 2`. -/
theorem square_radius : ∑ i, ‖b2 i‖ = 2 := by
  norm_num [Fin.sum_univ_two]

/-- Hence the closed cell of the square lattice lies in the closed ball of radius `2`. -/
example : wignerSeitzCell (span ℤ (Set.range b2)) ⊆ Metric.closedBall 0 2 := by
  rw [← square_radius]
  exact wignerSeitzCell_subset_closedBall b2

end Coelestis.SolidState.WignerSeitzCellTest
