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

namespace SZTest
open Coelestis.CriticalPhenomena
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- k = 1/2: c₂ = (1 - 1/4)(1/4) = 3/16 and c₋₁ = -1/2.
example : AddCircle.fourierCoeff (isingSquaredSymbol (1 / 2)) 2 = 3 / 16 := by
  rw [ising_squared_symbol_fourier (by norm_num [abs_of_pos])]
  norm_num

example : AddCircle.fourierCoeff (isingSquaredSymbol (1 / 2)) (-1) = -1 / 2 := by
  rw [ising_squared_symbol_fourier (by norm_num [abs_of_pos])]
  norm_num
end SZTest
