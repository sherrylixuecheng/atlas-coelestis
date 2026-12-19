import Coelestis.CriticalPhenomena.MerminWagnerSquareInfrared

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : merminWagnerSquareModes 0 1 1 = 0 := by
  simp [merminWagnerSquareModes]

example : Real.log 2 / 3 ≤ merminWagnerSquareModes 1 1 1 := by
  simpa using merminWagner_square_log_lower 1 1 1 (by norm_num) (by norm_num) (by norm_num)

end Coelestis.CriticalPhenomena
