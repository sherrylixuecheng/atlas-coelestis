import Coelestis.CriticalPhenomena.HarrisTurningGluing

/-! At radii one, a right turn attached to the boundary, its mirror and one
horizontal bond give a glued crossing. A translation pulls back the state
of the expected physical bond. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

private abbrev openPrimal : HarrisConfig := fun _ ↦ true

private theorem open_turn : openPrimal ∈ harrisTurningEvent 1 1 := by
  let P : gridGraphZ2.Walk (1, 0) (1, 1) :=
    Walk.cons (by rw [gridGraphZ2_adj]; decide) Walk.nil
  have hP : harrisOpenSquareVerticalWalk 1 openPrimal P := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro x hx
      simp [P] at hx
      rcases hx with rfl | rfl <;> decide
    · rw [show openPrimal = fun _ ↦ true from rfl, bondOpenGraph_true]
      exact P.edges_subset_edgeSet
  exact ⟨(1, 0), (1, 1), P, hP, (1, 0), P.start_mem_support, (1, 0), rfl,
    by decide, by decide, ⟨Walk.nil⟩⟩

example : openPrimal ∈ harrisGluedCrossingEvent 1 1 := by
  apply harris_turns_and_square_crossing_glue 1 1 (by decide) (by decide)
  refine ⟨⟨open_turn, open_turn⟩, ?_⟩
  have hAdj : gridGraphZ2.Adj (0, 0) (1, 0) := gridGraphZ2_adj_add_one_fst 0 0
  have hEnds : ∀ x ∈ s((0, 0), (1, 0)),
      x ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} : Set (ℤ × ℤ)) := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> norm_num
  refine ⟨(0, 0), by norm_num, rfl, (1, 0), by norm_num, rfl, ⟨Walk.cons ?_ Walk.nil⟩⟩
  exact (gridGraphZ2.bondOpenGraph_adj _ _ _).mpr ⟨hAdj, by
    simp only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
      ite_eq_left hEnds, openPrimal]⟩

example (ω : HarrisConfig) :
    harrisGluePull (gridTranslateIso (-2, 0)) ω (horizGridEdge 0 0) =
      ω (horizGridEdge (-2) 0) := by
  rfl

end Coelestis.CriticalPhenomena
