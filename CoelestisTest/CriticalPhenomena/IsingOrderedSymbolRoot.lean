import Coelestis.CriticalPhenomena.IsingOrderedSymbolRoot

open Coelestis.CriticalPhenomena

example (x : AddCircle (1 : ℝ)) :
    Complex.exp (isingDiagonalLogSymbol 0 x) = 1 := by
  simp [isingDiagonalLogSymbol]
