import Coelestis.CriticalPhenomena.HarrisFixedAspectReduction

/-! An explicit two-edge crossing at width zero can be clipped and widened.
Closing every bond prevents any left-to-right crossing at positive length. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

private abbrev allOpen : HarrisConfig := fun _ ↦ true
private abbrev allClosed : HarrisConfig := fun _ ↦ false

private theorem open_step (j : ℤ) (hj : 0 ≤ j) (hJ : j + 1 ≤ 2) :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig
      {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 0} allOpen)).Adj (j, 0) (j + 1, 0) := by
  have hInside : ∀ p ∈ s((j, 0), (j + 1, 0)),
      p ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 0} : Set (ℤ × ℤ)) := by
    intro p hp
    rcases Sym2.mem_iff.mp hp with rfl | rfl
    · exact ⟨hj, by omega, le_rfl, le_rfl⟩
    · exact ⟨by omega, hJ, le_rfl, le_rfl⟩
  exact (gridGraphZ2.bondOpenGraph_adj _ _ _).mpr
    ⟨gridGraphZ2_adj_add_one_fst j 0, by
      simp only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
        ite_eq_left hInside, allOpen]⟩

example : allOpen ∈ harrisOpenRectangleCrossing 1 1 := by
  apply harris_openRectangleCrossing_subset (L := 2) (W := 0)
    (by decide) (by decide) (by decide)
  exact ⟨(0, 0), ⟨by decide, by decide, by decide, by decide⟩, rfl,
    (2, 0), ⟨by decide, by decide, by decide, by decide⟩, rfl,
      ⟨Walk.cons (open_step 0 (by decide) (by decide))
        (Walk.cons (open_step 1 (by decide) (by decide)) Walk.nil)⟩⟩

example : allClosed ∉ harrisOpenRectangleCrossing 1 0 := by
  rintro ⟨u, _, hu, v, _, hv, hReach⟩
  have hCfg (region : Set (ℤ × ℤ)) : harrisOpenStripConfig region allClosed = allClosed := by
    funext e
    simp [harrisOpenStripConfig, harrisStripConfig, allClosed]
  rw [hCfg, bondOpenGraph_false, reachable_bot] at hReach
  rw [hReach, hv] at hu
  omega

end Coelestis.CriticalPhenomena
