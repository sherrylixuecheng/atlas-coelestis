import Coelestis.CriticalPhenomena.BerlinKacZeroMode

open Coelestis.CriticalPhenomena

example : (Fintype.card (Fin 1) : ℝ) * 2 ≤ (1 / 2 : ℝ)⁻¹ := by
  exact (berlinKac_zero_mode_condenses (fun _ : Fin 1 => 0) 0 2 (1 / 2) 2
    (by norm_num) (by norm_num) rfl
    (by intro i hi; fin_cases i; exact (hi rfl).elim)
    (by norm_num [berlinKacResolvent, Fin.sum_univ_one])
    (by norm_num)).1

namespace BKTest
open Coelestis.CriticalPhenomena

-- Three modes with gaps (0, 2, 4), m = 1/10, δ = 3: N δ = 9 ≤ 1/m = 10.
private noncomputable def gap3 : Fin 3 → ℝ := ![0, 2, 4]

example : (Fintype.card (Fin 3) : ℝ) * 3 ≤ (1 / 10 : ℝ)⁻¹ :=
  (berlinKac_zero_mode_condenses gap3 0 (berlinKacResolvent gap3 (1 / 10) / 3) (1 / 10) 3
    (by norm_num) (by norm_num) (by simp [gap3])
    (by intro i hi; fin_cases i <;> simp_all [gap3])
    (by simp; ring)
    (by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp [berlinKacResolvent, gap3, Fin.sum_univ_three]
      norm_num)).1

end BKTest
