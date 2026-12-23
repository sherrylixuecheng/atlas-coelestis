import CoelestisStatements.CriticalPhenomena.IsingDiagonalSymbol
import CoelestisStatements.CriticalPhenomena.YangMagnetization

/-!
# CP-103 · Strong Szegő regularity of the ordered Ising log symbol

The two opposite logarithmic Fourier coefficients at each nonzero
frequency have equal magnitude. Their weighted squared magnitudes sum
to minus one half of log(1−k²), proving the finite weighted Fourier
energy needed by strong Szegő asymptotics for this symbol. The theorem
does not derive the Toeplitz representation of the spin correlation or
the strong Szegő determinant limit.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneSzego : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Exact weighted Fourier energy over the two nonzero frequency directions. -/
theorem ising_log_symbol_szego_energy {k : ℝ} (hk : |k| < 1) :
    HasSum (fun j : ℕ =>
      (((j + 1 : ℕ) : ℝ)) *
        (‖AddCircle.fourierCoeff (isingDiagonalLogSymbol k) (j + 1 : ℕ)‖ ^ 2 +
          ‖AddCircle.fourierCoeff (isingDiagonalLogSymbol k) (-((j + 1 : ℕ) : ℤ))‖ ^ 2))
      (-(Real.log (1 - k ^ 2) / 2)) := by
  sorry

end Coelestis.CriticalPhenomena
