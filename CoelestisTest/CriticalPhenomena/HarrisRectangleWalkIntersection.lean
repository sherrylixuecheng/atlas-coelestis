import Coelestis.CriticalPhenomena.HarrisRectangleWalkIntersection

/-! A two-by-two lattice box has perpendicular edge paths through its central site.
These paths give a nondegenerate joint witness of the rectangle assumptions. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

private def horizontalCrossing : gridGraphZ2.Walk (0, 1) (2, 1) :=
  Walk.cons (v := (1, 1)) (by rw [gridGraphZ2_adj]; decide)
    (Walk.cons (by rw [gridGraphZ2_adj]; decide) Walk.nil)

private def verticalCrossing : gridGraphZ2.Walk (1, 0) (1, 2) :=
  Walk.cons (v := (1, 1)) (by rw [gridGraphZ2_adj]; decide)
    (Walk.cons (by rw [gridGraphZ2_adj]; decide) Walk.nil)

example : ∃ x, x ∈ horizontalCrossing.support ∧ x ∈ verticalCrossing.support := by
  refine harris_rectangle_walks_share_vertex 0 2 0 2 horizontalCrossing verticalCrossing
    rfl rfl rfl rfl ?_ ?_
  · intro x hx
    simp [horizontalCrossing] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro x hx
    simp [verticalCrossing] at hx
    rcases hx with rfl | rfl | rfl <;> decide

example : (1, 1) ∈ horizontalCrossing.support ∧ (1, 1) ∈ verticalCrossing.support := by
  simp [horizontalCrossing, verticalCrossing]

end Coelestis.CriticalPhenomena
