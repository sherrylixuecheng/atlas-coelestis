import Coelestis.CondensedMatter.LiebMattisDimer

namespace Coelestis.CondensedMatter

-- Unnormalized singlet with Rayleigh energy −3/4 at unit exchange.
example :
    dimerNormSq (![0, 1, -1, 0] : Fin 4 → ℝ) = 2 ∧
    dimerExchangeEnergy 1 ![0, 1, -1, 0] = -3 / 2 ∧
    dimerTotalSpinSq ![0, 1, -1, 0] = 0 := by
  refine ⟨by norm_num [dimerNormSq], by norm_num [dimerExchangeEnergy], ?_⟩
  ext i
  fin_cases i <;> norm_num [dimerTotalSpinSq]

-- A triplet state has strictly higher Rayleigh energy and nonzero total spin.
example :
    dimerExchangeEnergy 1 ![1, 0, 0, 0] = 1 / 4 ∧
    dimerTotalSpinSq ![1, 0, 0, 0] = ![2, 0, 0, 0] := by
  refine ⟨by norm_num [dimerExchangeEnergy], ?_⟩
  ext i
  fin_cases i <;> norm_num [dimerTotalSpinSq]

end Coelestis.CondensedMatter
