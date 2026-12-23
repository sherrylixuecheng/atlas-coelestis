import Coelestis.CriticalPhenomena.BerlinKacFullLogError

/-!
CP-19 · A genuine saddle with a single zero mode and positive inverse temperature.
-/

set_option autoImplicit false

open Coelestis.CriticalPhenomena
open scoped BigOperators

example : let error := ∑ i ∈ (Finset.univ : Finset Unit).erase (),
      (Real.log (1 + (0 : ℝ)) - Real.log 0)
    0 ≤ error ∧ error ≤ (1 - 1) / (1 : ℝ) := by
  simpa using berlinKac_excited_log_error (fun _ : Unit => 0) () 1 1 1
    (by norm_num) (by norm_num) rfl (by simp)
    (by norm_num [berlinKacResolvent]) (by simp)

namespace Coelestis.CriticalPhenomena

example : |Real.log (1 / 2 : ℝ)| ≤ Real.log 2 + 1 := by
  have h := berlinKac_full_log_error (ι := Unit) (fun _ => 0) ()
    2 (1 / 2) 1 (by norm_num) (by norm_num) rfl
    (fun i hi => (hi (Subsingleton.elim _ _)).elim)
    (by norm_num [berlinKacResolvent])
    (by norm_num [Finset.univ_unique])
    (by norm_num)
  norm_num [Finset.univ_unique] at h ⊢
  exact h

/-! Two modes with gaps `0` and `4`, saddle `m = 1/2`, `β = 10/9`, `δ = 1/2`:
`1/m + 1/(m + 4) = 2 + 2/9 = 2β`, the excited deficit `1/4 ≤ 2(β − δ) = 11/9`, and
`2δ = 1`. The excited error is `log(9/2) − log 4 = log(9/8)`, strictly positive. -/

private lemma twoMode_saddle :
    berlinKacResolvent (![0, 4] : Fin 2 → ℝ) (1 / 2) = (Fintype.card (Fin 2) : ℝ) * (10 / 9) := by
  norm_num [berlinKacResolvent, Fin.sum_univ_two]

private lemma twoMode_erase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide

example : let error := ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0,
      (Real.log (1 / 2 + (![0, 4] : Fin 2 → ℝ) i) - Real.log ((![0, 4] : Fin 2 → ℝ) i))
    0 ≤ error ∧ error ≤ (10 / 9 - 1 / 2) / (1 / 2 : ℝ) := by
  apply berlinKac_excited_log_error (![0, 4] : Fin 2 → ℝ) 0 (10 / 9) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) rfl
    (fun i hi => by fin_cases i <;> simp_all) twoMode_saddle
  rw [twoMode_erase]
  norm_num

example : Real.log (1 / 2 + (![0, 4] : Fin 2 → ℝ) 1) - Real.log ((![0, 4] : Fin 2 → ℝ) 1) =
    Real.log (9 / 8) := by
  rw [← Real.log_div (by norm_num) (by norm_num)]
  norm_num

example : |((∑ i, Real.log (1 / 2 + (![0, 4] : Fin 2 → ℝ) i)) -
      ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0, Real.log ((![0, 4] : Fin 2 → ℝ) i)) /
      (Fintype.card (Fin 2) : ℝ)| ≤
    (Real.log ((Fintype.card (Fin 2) : ℝ) * (10 / 9)) + (10 / 9 - 1 / 2) / (1 / 2)) /
      (Fintype.card (Fin 2) : ℝ) :=
  berlinKac_full_log_error (![0, 4] : Fin 2 → ℝ) 0 (10 / 9) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) rfl (fun i hi => by fin_cases i <;> simp_all) twoMode_saddle
    (by rw [twoMode_erase]; norm_num) (by norm_num)

end Coelestis.CriticalPhenomena
