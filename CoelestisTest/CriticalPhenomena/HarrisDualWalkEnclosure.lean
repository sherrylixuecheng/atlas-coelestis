import Coelestis.CriticalPhenomena.HarrisDualWalkEnclosure

/-! The four edges of a unit dual square supply a nonempty enclosure witness. Independently,
its left edge crosses the origin's leftward ray exactly once. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

private abbrev closedPrimal : HarrisConfig := fun _ => false

private theorem unitDualSquare_step {a b : ℤ × ℤ} (hab : gridGraphZ2.Adj a b) :
    (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv closedPrimal)).Adj a b := by
  apply (gridGraphZ2.bondOpenGraph_adj _ _ _).2
  exact ⟨hab, by simp [planarDualConfigEquiv_apply, closedPrimal]⟩

private def unitDualLeft :
    (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv closedPrimal)).Walk (-1, 0) (-1, -1) :=
  Walk.cons (unitDualSquare_step (by rw [gridGraphZ2_adj]; decide)) Walk.nil

private def unitDualBottom :
    (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv closedPrimal)).Walk (-1, -1) (0, -1) :=
  Walk.cons (unitDualSquare_step (by rw [gridGraphZ2_adj]; decide)) Walk.nil

private def unitDualRight :
    (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv closedPrimal)).Walk (0, -1) (0, 0) :=
  Walk.cons (unitDualSquare_step (by rw [gridGraphZ2_adj]; decide)) Walk.nil

private def unitDualTop :
    (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv closedPrimal)).Walk (0, 0) (-1, 0) :=
  Walk.cons (unitDualSquare_step (by rw [gridGraphZ2_adj]; decide)) Walk.nil

example : leftRayIndex unitDualLeft (0, 0) = 1 := by
  simp only [leftRayIndex, unitDualLeft, dartSum_cons, dartSum_nil, add_zero]
  decide

example : ∃ S : Set (ℤ × ℤ), S.Finite ∧ (0, 0) ∈ S ∧
    ∀ e ∈ primalEdgeBoundary S, closedPrimal e = false := by
  refine harris_finite_closed_boundary_of_dual_side_walks (ω := closedPrimal)
    unitDualLeft unitDualBottom unitDualRight unitDualTop ?_ ?_ ?_ ?_
  all_goals intro p hp
  · simp [unitDualLeft] at hp
    rcases hp with rfl | rfl <;> decide
  · simp [unitDualBottom] at hp
    rcases hp with rfl | rfl <;> decide
  · simp [unitDualRight] at hp
    rcases hp with rfl | rfl <;> decide
  · simp [unitDualTop] at hp
    rcases hp with rfl | rfl <;> decide

end Coelestis.CriticalPhenomena
