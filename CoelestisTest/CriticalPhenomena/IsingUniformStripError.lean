import Coelestis.CriticalPhenomena.IsingUniformStripError

open Coelestis.CriticalPhenomena Matrix

example (w : ℕ) (a b c : Fin (w+1) → Bool) :
    isingTorusTransfer w 0 a b ≤ isingTorusTransfer w 0 a c := by
  simpa using ising_target_row_ratio w 0 a b c

example (h : ℕ) :
    (2:ℝ)^(h+1) ≤ 1 * trace ((!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ)^(h+1)) ∧
    trace ((!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ)^(h+1)) ≤ 1 * (2:ℝ)^(h+1) := by
  apply ising_trace_column_bound _ (fun _ => 1)
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; norm_num
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
