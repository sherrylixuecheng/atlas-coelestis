import Coelestis.CriticalPhenomena.IsingSquaredSymbolSzego

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open Filter
open scoped Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

example (x : AddCircle (1 : ℝ)) : isingSquaredSymbol 0 x = 1 := by simp [isingSquaredSymbol]

example : AddCircle.fourierCoeff (isingSquaredSymbol 0) (-1) = 0 := by
  rw [ising_squared_symbol_fourier (by norm_num)]
  norm_num

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

#check ising_squared_symbol_toeplitz_limit_zero

end Coelestis.CriticalPhenomena
