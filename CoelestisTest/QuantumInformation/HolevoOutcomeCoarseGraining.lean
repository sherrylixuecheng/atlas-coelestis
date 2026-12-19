import Coelestis.QuantumInformation.HolevoOutcomeCoarseGraining

/-! # Two fine outcomes, one with zero signal probability. -/
set_option autoImplicit false
namespace Coelestis.QuantumInformation

example : (1 : ℝ) * (Real.log 1 - Real.log 1) ≤
    1 * (Real.log 1 - Real.log (1 / 2)) := by
  have h := holevo_log_sum (![0, 1] : Fin 2 → ℝ) (fun _ => 1 / 2)
    (by intro i; fin_cases i <;> norm_num) (by intro i; norm_num)
  simpa [Fin.sum_univ_two] using h

end Coelestis.QuantumInformation
