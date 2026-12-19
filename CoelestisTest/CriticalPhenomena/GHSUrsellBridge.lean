import Coelestis.CriticalPhenomena.GHSUrsellBridge

open Coelestis.CriticalPhenomena

example : isingUrsell3 (ghsSubsets (fun i j : Fin 3 => if i < j then 2 else 0)
    (fun i => (i.val : ℝ))) 0 1 2 ≤ 0 :=
  ghs_ursell_all_sites _ _ (fun i => by simp)
    (fun i j => by split <;> norm_num) (fun i => by positivity) 0 1 2

example (h : Fin 1 → ℝ) (s : Fin 1 → Bool) :
    gksWeight (ghsSubsets (fun _ _ => 0) h) s = Real.exp (ghsField h s) := by
  rw [ghs_subset_weight _ _ (fun _ => rfl)]
  simp [ghsLogWeight]
