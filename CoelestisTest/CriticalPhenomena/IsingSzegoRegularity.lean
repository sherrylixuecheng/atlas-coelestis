import Coelestis.CriticalPhenomena.IsingSzegoRegularity

open Coelestis.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

example :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
      (‖AddCircle.fourierCoeff (isingDiagonalLogSymbol 0) (j + 1 : ℕ)‖ ^ 2 +
        ‖AddCircle.fourierCoeff (isingDiagonalLogSymbol 0) (-((j + 1 : ℕ) : ℤ))‖ ^ 2)) = 0 := by
  rw [(ising_log_symbol_szego_energy (k := 0) (by norm_num)).tsum_eq]
  norm_num

/-- Known answer at k = 1/2: the weighted Fourier energy is −½ log(1 − 1/4) = −½ log(3/4) > 0. -/
example :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
      (‖AddCircle.fourierCoeff (isingDiagonalLogSymbol (1 / 2)) (j + 1 : ℕ)‖ ^ 2 +
        ‖AddCircle.fourierCoeff (isingDiagonalLogSymbol (1 / 2)) (-((j + 1 : ℕ) : ℤ))‖ ^ 2)) =
      -(Real.log (3 / 4) / 2) := by
  rw [(ising_log_symbol_szego_energy (k := 1 / 2) (by norm_num [abs_of_pos])).tsum_eq]
  norm_num
