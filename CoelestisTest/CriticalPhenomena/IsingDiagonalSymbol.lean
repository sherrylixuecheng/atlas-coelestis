import Coelestis.CriticalPhenomena.IsingDiagonalSymbol
import Coelestis.CriticalPhenomena.YangMagnetization

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- The admissible parameter k = 1/4 gives first log modes with opposite signs.
example :
    AddCircle.fourierCoeff (isingDiagonalLogSymbol (1 / 4)) 1 = (1 / 8 : ℂ) ∧
    AddCircle.fourierCoeff (isingDiagonalLogSymbol (1 / 4)) (-1) = -(1 / 8 : ℂ) := by
  obtain ⟨hpos, hneg⟩ := (ising_diagonal_log_symbol_fourier (k := 1 / 4) (by norm_num)).2
    1 (by norm_num)
  constructor
  · convert hpos using 1; norm_num
  · convert hneg using 1; norm_num

-- The log symbol is zero at z = 1, selecting the branch normalized there.
example (k : ℝ) : isingDiagonalLogSymbol k 0 = 0 := by
  simp [isingDiagonalLogSymbol]

-- CP-36's first log-Szegő term is the product of the two actual Fourier modes.
example :
    AddCircle.fourierCoeff (isingDiagonalLogSymbol (1 / 4)) 1 *
      AddCircle.fourierCoeff (isingDiagonalLogSymbol (1 / 4)) (-1) =
        (isingDiagonalSzegoTerm (1 / 4) 0 : ℂ) := by
  obtain ⟨hpos, hneg⟩ := (ising_diagonal_log_symbol_fourier (k := 1 / 4) (by norm_num)).2
    1 (by norm_num)
  norm_num at hpos hneg
  rw [hpos, hneg]
  norm_num [isingDiagonalSzegoTerm]

end Coelestis.CriticalPhenomena
