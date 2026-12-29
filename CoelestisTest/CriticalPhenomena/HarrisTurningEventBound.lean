import Coelestis.CriticalPhenomena.HarrisTurningEventBound

/-! In the fully open configuration one vertical bond and one horizontal bond exhibit a turn.
The fully closed configuration has no vertical crossing of a unit square. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

example : (fun _ ↦ true) ∈ harrisTurningEvent 1 1 := by
  let P : gridGraphZ2.Walk (0, 0) (0, 1) :=
    Walk.cons (by rw [gridGraphZ2_adj]; decide) Walk.nil
  have hP : harrisOpenSquareVerticalWalk 1 (fun _ ↦ true) P := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro x hx
      simp [P] at hx
      rcases hx with rfl | rfl <;> decide
    · rw [bondOpenGraph_true]
      exact P.edges_subset_edgeSet
  have hInside : ∀ x ∈ s(((1 : ℤ), (0 : ℤ)), (0, 0)),
      x ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * 1} : Set (ℤ × ℤ)) := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> norm_num
  refine ⟨(0, 0), (0, 1), P, hP, (0, 0), P.start_mem_support, (1, 0), rfl,
    by decide, by decide, ⟨Walk.cons ?_ Walk.nil⟩⟩
  exact (gridGraphZ2.bondOpenGraph_adj _ _ _).mpr
    ⟨(gridGraphZ2_adj_add_one_fst 0 0).symm, by
      simp only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
        ite_eq_left hInside]⟩

example : (fun _ ↦ false) ∉ harrisOpenSquareVertical 1 := by
  rintro ⟨u, v, P, hu, hv, _, hEdges⟩
  have hConn : (gridGraphZ2.bondOpenGraph (fun _ ↦ false)).Reachable u v :=
    ⟨P.transfer _ hEdges⟩
  rw [bondOpenGraph_false, reachable_bot] at hConn
  rw [hConn, hv] at hu
  omega

end Coelestis.CriticalPhenomena
