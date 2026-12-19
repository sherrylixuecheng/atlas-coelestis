import Coelestis.CriticalPhenomena.BerlinKacZeroMode

open Coelestis.CriticalPhenomena

example : (Fintype.card (Fin 1) : ℝ) * 2 ≤ (1 / 2 : ℝ)⁻¹ := by
  exact (berlinKac_zero_mode_condenses (fun _ : Fin 1 => 0) 0 2 (1 / 2) 2
    (by norm_num) (by norm_num) rfl
    (by intro i hi; fin_cases i; exact (hi rfl).elim)
    (by norm_num [berlinKacResolvent, Fin.sum_univ_one])
    (by norm_num)).1
