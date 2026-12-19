import Coelestis.CriticalPhenomena.MerminWagnerOperatorModes

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ (mwAverage (fun _ => 1) (Aᴴ * A + A * Aᴴ)).re := by
  have h := mw_gibbs_mode (fun _ => 1) (fun _ => 0) 2 (fun _ => one_pos)
    (by norm_num) (by intros; simp) A 0 0 1 one_pos
    (by simp) (by simp [mwAverage, Ring.lie_def])
  norm_num at h
  exact h
