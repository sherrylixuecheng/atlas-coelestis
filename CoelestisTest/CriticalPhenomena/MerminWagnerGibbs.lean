import Coelestis.CriticalPhenomena.MerminWagnerGibbs

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example : mwAverage (fun _ : Fin 2 => (1/2 : ℝ))
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  norm_num [mwAverage, Fin.sum_univ_two]

example (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖mwAverage (fun _ => 1) ⁅C,A⁆‖ ^ 2 ≤
      (mwAverage (fun _ => 1) (Aᴴ * A + A * Aᴴ)).re *
      (1/2 * (mwAverage (fun _ => 1) ⁅C, ⁅diagonal (fun _ : Fin 2 => (0 : ℂ)), Cᴴ⁆⁆).re) := by
  simpa using mw_gibbs_bogoliubov (fun _ => 0) 1 1 one_pos one_pos A C

example : 0 ≤ ((2:ℝ)-1)*Real.log 2 ∧
    ((2:ℝ)-1)^2 ≤ (2+1) * (1/2 * ((2-1)*Real.log 2)) :=
  mw_transition (by norm_num) one_pos one_pos (by simp)
