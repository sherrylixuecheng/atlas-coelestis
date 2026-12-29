import Coelestis.CriticalPhenomena.HarrisAnnulusStripCrossings

/-! At radii one, dual-open walks on the perimeter of the lattice square supply all
four strip hypotheses. For two of the strips the southwest vertex is the unique
common vertex, an independent check on the corner geometry. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

private abbrev closedPrimal : HarrisConfig := fun _ => false

private noncomputable abbrev openDual := gridGraphZ2.bondOpenGraph (planarDualConfigEquiv closedPrimal)

private theorem openStep {a b : ℤ × ℤ} (hab : gridGraphZ2.Adj a b) : openDual.Adj a b :=
  (gridGraphZ2.bondOpenGraph_adj _ _ _).2
    ⟨hab, by simp [planarDualConfigEquiv_apply, closedPrimal]⟩

private def left : openDual.Walk (-1, -1) (-1, 1) :=
  Walk.cons (v := (-1, 0)) (openStep (by rw [gridGraphZ2_adj]; decide))
    (Walk.cons (openStep (by rw [gridGraphZ2_adj]; decide)) Walk.nil)

private def bottom : openDual.Walk (-1, -1) (1, -1) :=
  Walk.cons (v := (0, -1)) (openStep (by rw [gridGraphZ2_adj]; decide))
    (Walk.cons (openStep (by rw [gridGraphZ2_adj]; decide)) Walk.nil)

private def right : openDual.Walk (1, -1) (1, 1) :=
  Walk.cons (v := (1, 0)) (openStep (by rw [gridGraphZ2_adj]; decide))
    (Walk.cons (openStep (by rw [gridGraphZ2_adj]; decide)) Walk.nil)

private def top : openDual.Walk (-1, 1) (1, 1) :=
  Walk.cons (v := (0, 1)) (openStep (by rw [gridGraphZ2_adj]; decide))
    (Walk.cons (openStep (by rw [gridGraphZ2_adj]; decide)) Walk.nil)

example (p : ℤ × ℤ) : p ∈ bottom.support ∧ p ∈ left.support ↔ p = (-1, -1) := by
  simp only [bottom, left, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp_all
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩

example : ∃ S : Set (ℤ × ℤ), S.Finite ∧ (0, 0) ∈ S ∧
    ∀ e ∈ primalEdgeBoundary S, closedPrimal e = false := by
  refine harris_finite_closed_boundary_of_dual_strip_crossings (ω := closedPrimal)
    1 1 (by decide) (by decide) left bottom right top
    rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · intro p hp
    simp [left] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp
    simp [bottom] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp
    simp [right] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp
    simp [top] at hp
    rcases hp with rfl | rfl | rfl <;> decide

end Coelestis.CriticalPhenomena
