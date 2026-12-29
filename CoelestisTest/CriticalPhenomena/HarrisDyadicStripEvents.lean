import Coelestis.CriticalPhenomena.HarrisDyadicStripEvents

/-! The fully closed primal configuration gives a left strip crossing at radius one.
The lower bond of the walk is absent when the same configuration is masked to
the empty dual region. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

private abbrev closedPrimal : HarrisConfig := fun _ ↦ false

private def leftRegion : Set (ℤ × ℤ) :=
  {x | (-1 : ℤ) ≤ x.1 ∧ x.1 ≤ -1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1}

private theorem region_open {u v : ℤ × ℤ} (hadj : gridGraphZ2.Adj u v)
    (hu : u ∈ leftRegion) (hv : v ∈ leftRegion) :
    (gridGraphZ2.bondOpenGraph (harrisStripConfig leftRegion closedPrimal)).Adj u v := by
  have hRegion : ∀ x ∈ s(u,v), x ∈ leftRegion := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hv
  exact (gridGraphZ2.bondOpenGraph_adj _ _ _).mpr
    ⟨hadj, by simp [harrisStripConfig, hRegion, closedPrimal]⟩

example : closedPrimal ∈ harrisAnnulusStripEvent 1 1 0 := by
  refine ⟨(-1, -1), ?_, (-1, 1), ?_, ⟨?_⟩⟩
  · norm_num [harrisAnnulusStripEvent]
  · norm_num [harrisAnnulusStripEvent]
  · exact Walk.cons (v := (-1, 0))
      (region_open (by rw [gridGraphZ2_adj]; decide) (by norm_num [leftRegion])
        (by norm_num [leftRegion]))
      (Walk.cons (region_open (by rw [gridGraphZ2_adj]; decide) (by norm_num [leftRegion])
        (by norm_num [leftRegion])) Walk.nil)

example : harrisStripConfig ∅ closedPrimal (vertGridEdge (-1) (-1)) = false := by
  classical
  have h : ¬ ∀ x ∈ (vertGridEdge (-1) (-1)).val, x ∈ (∅ : Set (ℤ × ℤ)) := by
    intro hRegion
    exact hRegion (-1, -1) (Sym2.mem_mk_left _ _)
  simp only [harrisStripConfig, ite_eq_right h]

end Coelestis.CriticalPhenomena
