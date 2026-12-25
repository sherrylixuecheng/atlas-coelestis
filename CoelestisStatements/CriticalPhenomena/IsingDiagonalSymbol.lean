import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Log-symbol Fourier coefficients for diagonal Ising correlations (partial CP-06)

For the ordered-phase diagonal Toeplitz symbol of the zero-field isotropic square-lattice
Ising model, the parameter is `k = sinh(2 β J)^(-2) < 1`. We use the unit-period circle
and the logarithm obtained by taking half the difference of the principal logarithms of
the numerator and denominator of the squared symbol. Both arguments lie in the disk
of radius `|k|` about 1, so this choice is continuous. The complex logarithm series
and orthogonality of the Fourier monomials give its zero mean and its opposite
coefficients at positive and negative frequencies. The determinant representation,
its Szegő limit and thermodynamic clustering are separate steps.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneDiagonalSymbol : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The continuous log of the ordered-phase diagonal symbol, with the numerator carrying
the negative Fourier mode. -/
noncomputable def isingDiagonalLogSymbol (k : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  (Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier (-1) x) -
    Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier 1 x)) / 2


local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

/-- The Fourier mean vanishes and the coefficients at each pair of nonzero opposite
frequencies are determined by the complex logarithm Taylor series. -/
theorem ising_diagonal_log_symbol_fourier {k : ℝ} (hk : |k| < 1) :
    unitPeriodFourierCoeff (isingDiagonalLogSymbol k) 0 = 0 ∧
    ∀ n : ℕ, 0 < n →
      unitPeriodFourierCoeff (isingDiagonalLogSymbol k) (n : ℤ) = (k : ℂ) ^ n / (2 * n) ∧
      unitPeriodFourierCoeff (isingDiagonalLogSymbol k) (-(n : ℤ)) = -((k : ℂ) ^ n / (2 * n)) := by
  sorry

end Coelestis.CriticalPhenomena
