import Coelestis.CondensedMatter.LiebMattisTrimer

namespace Coelestis.CondensedMatter

-- The ground state in the one-down sector has amplitudes (1, −2, 1).
example : trimerExchangeEnergy 1 ![0, 0, 1, -2, 1, 0, 0, 0] = -6 := by
  norm_num [trimerExchangeEnergy]

example :
    trimerTotalSpinSq ![0, 0, 1, -2, 1, 0, 0, 0] =
      ![0, 0, 3/4, -3/2, 3/4, 0, 0, 0] := by
  have h := (trimer_exchange_ground_spin_half (J := 1) one_pos).2.2
    ![0, 0, 1, -2, 1, 0, 0, 0] (by norm_num [trimerExchangeEnergy, trimerNormSq])
  rw [h]
  funext i
  fin_cases i <;> norm_num

-- A fully polarized state lies in the spin-three-halves sector.
example : trimerExchangeEnergy 2 ![1, 0, 0, 0, 0, 0, 0, 0] = 1 := by
  rw [trimer_exchange_spin_three_halves]
  · norm_num [trimerNormSq]
  · funext i
    fin_cases i <;> norm_num [trimerTotalSpinSq]

end Coelestis.CondensedMatter
