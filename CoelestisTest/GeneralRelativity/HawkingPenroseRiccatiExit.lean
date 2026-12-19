import Coelestis.GeneralRelativity.HawkingPenroseRiccatiExit

/-! GR-14 test for a generator that enters immediately after zero. -/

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

end Coelestis.GeneralRelativity
