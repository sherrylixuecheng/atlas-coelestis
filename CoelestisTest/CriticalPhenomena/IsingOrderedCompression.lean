import Coelestis.CriticalPhenomena.IsingOrderedCompression

open Coelestis.CriticalPhenomena AddCircle
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

example (x : AddCircle (1 : ℝ)) :
    Complex.exp (isingDiagonalLogSymbol 0 x) = 1 := by
  simp [isingDiagonalLogSymbol]

example (x : AddCircle (1 : ℝ)) :
    0 < (Complex.exp (isingDiagonalLogSymbol (1/2) x)).re :=
  (ising_symbol_accretive (k := 1/2) (by norm_num)).2 x
