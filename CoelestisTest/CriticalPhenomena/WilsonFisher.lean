import Coelestis.CriticalPhenomena.WilsonFisher

/-! Non-Gaussian witness and exact truncated exponent checks at ε = 1/2. -/

set_option autoImplicit false

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

example : wilsonFisherBeta (1 / 2) (1 / 6) = 0 := by
  norm_num [wilsonFisherBeta]

example : (6 / 11 : ℝ) = 1 / 2 + (1 / 2) / 12 + (1 / 2) ^ 2 / (12 * (6 - 1 / 2)) ∧
    (12 / 11 : ℝ) = 1 + (1 / 2) / 6 + (1 / 2) ^ 2 / (6 * (6 - 1 / 2)) := by
  obtain ⟨hNu, hGamma, _, _, _⟩ :=
    wilsonFisher_exponentExpansion (1 / 2) (1 / 6) (11 / 6) 0 (6 / 11) (12 / 11)
      (1 / 11) (9 / 22) (11 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wilsonFisherBeta]) (by norm_num) rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hNu, hGamma⟩

end CoelestisTest.CriticalPhenomena
