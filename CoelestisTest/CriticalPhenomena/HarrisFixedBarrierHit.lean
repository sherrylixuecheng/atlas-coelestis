import Coelestis.CriticalPhenomena.HarrisFixedBarrierHit

/-! A right-side vertex already on the target is a first entrance even when all bonds
are closed. If start and target are distinct, an open bond can give the first entrance,
while the fully closed configuration cannot. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set
open scoped Classical

namespace Coelestis.CriticalPhenomena

private abbrev closedPrimal : HarrisConfig := fun _ ↦ false

example : closedPrimal ∈ harrisFirstMeetEvent univ {((0 : ℤ), (0 : ℤ))}
    {((0 : ℤ), (0 : ℤ))} {((0 : ℤ), (0 : ℤ))} := by
  have h : ((Set.univ : Set (ℤ × ℤ)) ∩ {(0, 0)} ∩ {(0, 0)}).Nonempty :=
    ⟨(0, 0), by simp⟩
  simp only [harrisFirstMeetEvent, ite_eq_left h, mem_univ]

example : closedPrimal ∉ harrisFirstMeetEvent univ {((1 : ℤ), (0 : ℤ))}
    {((0 : ℤ), (0 : ℤ))} {((0 : ℤ), (0 : ℤ))} := by
  have h : ¬ ((Set.univ : Set (ℤ × ℤ)) ∩ {(1, 0)} ∩ {(0, 0)}).Nonempty := by simp
  rw [harrisFirstMeetEvent, ite_eq_right h]
  simp [closedPrimal]

example : (fun _ ↦ true) ∈ harrisFirstMeetEvent univ {((1 : ℤ), (0 : ℤ))}
    {((0 : ℤ), (0 : ℤ))} {((0 : ℤ), (0 : ℤ))} := by
  have h : ¬ ((Set.univ : Set (ℤ × ℤ)) ∩ {(1, 0)} ∩ {(0, 0)}).Nonempty := by simp
  have hu : ((1 : ℤ), (0 : ℤ)) ∈
      ({(1, 0)} ∩ (Set.univ \ {(0, 0)}) : Set (ℤ × ℤ)) := by simp
  have ha : ((1 : ℤ), (0 : ℤ)) ∈ (Set.univ \ {(0, 0)} : Set (ℤ × ℤ)) := hu.2
  have hb : ((0 : ℤ), (0 : ℤ)) ∈ (Set.univ ∩ {(0, 0)} : Set (ℤ × ℤ)) := by simp
  have hEdge : (gridGraphZ2.bondOpenGraph (fun _ ↦ true)).Adj (1, 0) (0, 0) :=
    (gridGraphZ2.bondOpenGraph_adj _ _ _).mpr ⟨(gridGraphZ2_adj_add_one_fst 0 0).symm, rfl⟩
  rw [harrisFirstMeetEvent, ite_eq_right h]
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hu, mem_iUnion.mpr ⟨_,
    mem_iUnion.mpr ⟨ha, mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hb, ⟨Walk.nil⟩, hEdge⟩⟩⟩⟩⟩⟩

end Coelestis.CriticalPhenomena
