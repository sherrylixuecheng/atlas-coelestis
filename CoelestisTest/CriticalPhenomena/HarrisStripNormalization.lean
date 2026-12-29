import Coelestis.CriticalPhenomena.HarrisStripNormalization

/-! The width-zero unit rectangle has a crossing in the fully open configuration.
An integer rectangle with negative width has no crossings in any configuration. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

private abbrev openPrimal : HarrisConfig := fun _ ↦ true

example : openPrimal ∈ harrisOpenRectangleCrossing 1 0 := by
  have hAdj : gridGraphZ2.Adj (0, 0) (1, 0) := by
    rw [gridGraphZ2_adj]
    decide
  have hEnds : ∀ x ∈ s((0, 0), (1, 0)),
      x ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 0} : Set (ℤ × ℤ)) := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> norm_num
  refine ⟨(0, 0), by norm_num, rfl, (1, 0), by norm_num, rfl, ⟨Walk.cons ?_ Walk.nil⟩⟩
  apply (gridGraphZ2.bondOpenGraph_adj _ _ _).2
  refine ⟨hAdj, ?_⟩
  simp only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
    ite_eq_left hEnds, openPrimal]

example : harrisOpenRectangleCrossing 1 (-1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω h
  obtain ⟨u, hu, _, _, _, _, _⟩ := h
  have hy : 0 ≤ u.2 ∧ u.2 ≤ (-1 : ℤ) := hu.2.2
  omega

end Coelestis.CriticalPhenomena
