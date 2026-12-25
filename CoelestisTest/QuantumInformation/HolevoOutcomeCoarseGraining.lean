import Coelestis.QuantumInformation.HolevoOutcomeCoarseGraining

/-! # Tests for `HolevoOutcomeCoarseGraining` (QI-09).

Log-sum check: two fine outcomes, one with zero signal probability.
Coarse-graining witness: two recorded outcomes `a`, each refined by a within-block index `i`.
The signal `p = ((1/2, 0), (1/4, 1/4))` has a vanishing fine probability; the reference is
uniform, `q = 1/4`. Known answers: the block marginals of `p` and `q` both equal `(1/2, 1/2)`, so
the coarse relative entropy is `0`, while the fine relative entropy is `(1/2) log 2`. -/
set_option autoImplicit false
namespace Coelestis.QuantumInformation

example : (1 : ℝ) * (Real.log 1 - Real.log 1) ≤
    1 * (Real.log 1 - Real.log (1 / 2)) := by
  have h := holevo_log_sum (![0, 1] : Fin 2 → ℝ) (fun _ => 1 / 2)
    (by intro i; fin_cases i <;> norm_num) (by intro i; norm_num)
  simpa [Fin.sum_univ_two] using h

private noncomputable def hcP : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![1 / 4, 1 / 4]]

private noncomputable def hcQ : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 4

/-- Known answer: the coarse relative entropy vanishes. -/
private lemma coarse_eq :
    (∑ a, (∑ i, hcP a i) * (Real.log (∑ i, hcP a i) - Real.log (∑ i, hcQ a i))) = 0 := by
  norm_num [hcP, hcQ, Fin.sum_univ_two]

/-- Known answer: the fine relative entropy is `(1/2) log 2`. -/
private lemma fine_eq :
    (∑ a, ∑ i, hcP a i * (Real.log (hcP a i) - Real.log (hcQ a i))) = Real.log 2 / 2 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simp [hcP, hcQ, Fin.sum_univ_two]
  rw [h4]
  ring

/-- Witness: the coarse-graining inequality for this pair, here `0 ≤ (1/2) log 2`. -/
example : (0 : ℝ) ≤ Real.log 2 / 2 := by
  have h := holevo_coarse_grain_relative_entropy hcP hcQ
    (by intro a i; fin_cases a <;> fin_cases i <;> norm_num [hcP])
    (by intro a i; norm_num [hcQ])
  rwa [coarse_eq, fine_eq] at h

end Coelestis.QuantumInformation
