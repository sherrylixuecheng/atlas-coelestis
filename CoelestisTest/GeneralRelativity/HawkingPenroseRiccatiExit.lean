import Coelestis.GeneralRelativity.HawkingPenroseRiccatiExit

/-! GR-52.1–GR-52.2 tests with immediate exit and a positive Riccati window. -/

namespace Coelestis.GeneralRelativity

open Set

example : (2 : ℝ) ∈ Ioi 0 := by
  apply hawking_penrose_chronological_exit_of_riccati
    (I := Ioi 0) (J := (univ : Set ℝ)) (causal := (· ≤ ·)) (γ := id)
    (m := 1) (a := 1) (fun _ _ => mem_univ _) (fun _ _ _ h => h)
    (fun _ hp _ hpq => mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp hp) hpq))
    (by norm_num) (by norm_num)
  · intro T hT hBoundary
    have hTZero : T = 0 := le_antisymm
      (le_of_not_gt (hBoundary T ⟨hT, le_rfl⟩).2) hT
    subst T
    refine ⟨fun _ => -1, fun _ => 0, le_rfl, ?_, ?_⟩
    · intro s hs
      exact (hs.2.not_ge hs.1).elim
    · intro s hs
      exact (hs.2.not_ge hs.1).elim
  · norm_num

/-- The same hypotheses admit a boundary segment of length 1/2 and imply exit at time 2. -/
example : (∀ s ∈ Icc (0 : ℝ) (1 / 2), s ∈ (univ : Set ℝ) \ Ioi (1 / 2)) ∧
    (2 : ℝ) ∈ Ioi (1 / 2) := by
  refine ⟨fun s hs => ⟨mem_univ s, not_lt_of_ge hs.2⟩, ?_⟩
  refine hawking_penrose_chronological_exit_of_riccati
    (I := Ioi (1 / 2)) (J := (univ : Set ℝ)) (causal := (· ≤ ·)) (γ := id)
    (m := 1) (a := 1) (fun _ _ => mem_univ _) (fun _ _ _ h => h)
    (fun _ hp _ hpq => mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp hp) hpq))
    (by norm_num) (by norm_num) ?_
    (by norm_num)
  intro T hT hBoundary
  obtain ⟨_, _, _, _, _, hExpansion, _⟩ :=
    hawking_penrose_chronological_exit_riccati_sharp
  apply hExpansion T hT
  intro s hs
  refine ⟨mem_univ _, ?_⟩
  have hBeforeHalf : s ≤ (1 / 2 : ℝ) := le_of_not_gt (hBoundary s hs).2
  have hHalfLeOne : (1 / 2 : ℝ) ≤ 1 := by norm_num
  exact not_lt_of_ge (hBeforeHalf.trans hHalfLeOne)

end Coelestis.GeneralRelativity
