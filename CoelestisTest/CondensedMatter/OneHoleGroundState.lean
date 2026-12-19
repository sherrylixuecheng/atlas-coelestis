import Coelestis.CondensedMatter.OneHoleGroundState
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Coelestis.CondensedMatter

private def hopping (i j : Fin 2) : ℝ := if i = j then 0 else 1
private def oddMode (i : Fin 2) : ℝ := if i = 0 then 1 else -1

example :
    (∑ i : Fin 2, ∑ j : Fin 2, hopping i j * (oddMode i - oddMode j) ^ 2) = 8 := by
  have h := (oneHole_groundState_transform hopping (fun _ => 1) 1
    (by intro i j; simp [hopping, eq_comm])
    (by intro i j; unfold hopping; split <;> norm_num)
    (by intro i; norm_num)
    (by intro i; fin_cases i <;> norm_num [hopping, Fin.sum_univ_two])
    oddMode).1
  simp only [one_mul, mul_one] at h
  rw [← h]
  norm_num [Fin.sum_univ_two, hopping, oddMode]

example :
    (∑ i : Fin 2, ∑ j : Fin 2, hopping i j * (oddMode i - oddMode j) ^ 2) =
      2 * ((1 : ℝ) - (-1)) ^ 2 := by
  norm_num [Fin.sum_univ_two, hopping, oddMode]
