import Coelestis.CriticalPhenomena.IsingSquaredSymbolDeterminant

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open scoped Matrix

example : isingSquaredToeplitz (1 / 2) 2 (0 : Fin 2) 1 = -(1 / 2) := by
  norm_num [isingSquaredToeplitz]

example : (isingSquaredToeplitz (1 / 2) 8).det = 3 / 4 := by
  rw [show (8 : ℕ) = 7 + 1 by decide, ising_squared_toeplitz_det]
  norm_num

end Coelestis.CriticalPhenomena
