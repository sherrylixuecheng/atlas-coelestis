import CoelestisStatements.CriticalPhenomena.IsingSquaredSymbolDeterminant
import CoelestisStatements.CriticalPhenomena.IsingDiagonalSymbol
import CoelestisStatements.CriticalPhenomena.YangMagnetization

/-!
# CP-06 · Fourier identification and Szegő constant of the squared symbol

The exponential of twice the existing ordered-phase Ising log symbol
is the rational function (1−k z⁻¹)/(1−k z). Expand the denominator
geometrically and identify its Fourier coefficients using AddCircle.
The resulting Toeplitz determinants match the exact rational-symbol
formula. Their limit agrees with the previously computed logarithmic
Szegő series multiplied by four. This applies to the squared symbol,
which is distinct from the symbol used in the spin correlation.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneSquaredSymbolSzego : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def isingSquaredSymbol (k : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  (1 - (k : ℂ) * AddCircle.fourier (-1) x) / (1 - (k : ℂ) * AddCircle.fourier 1 x)

theorem ising_squared_symbol_eq_exp {k : ℝ} (hk : |k| < 1) (x : AddCircle (1 : ℝ)) :
    isingSquaredSymbol k x = Complex.exp (2 * isingDiagonalLogSymbol k x) := by
  sorry

theorem ising_squared_symbol_fourier {k : ℝ} (hk : |k| < 1) (d : ℤ) :
    AddCircle.fourierCoeff (isingSquaredSymbol k) d =
      if 0 ≤ d then (1 - (k : ℂ) ^ 2) * (k : ℂ) ^ d.toNat
      else if d = -1 then -(k : ℂ) else 0 := by
  sorry

theorem ising_squared_symbol_toeplitz_limit {k : ℝ} (hk : |k| < 1) :
    Tendsto
      (fun N : ℕ => (Matrix.of (fun i j : Fin (N + 1) =>
        AddCircle.fourierCoeff (isingSquaredSymbol k) ((i.val : ℤ) - (j.val : ℤ)))).det)
      atTop (𝓝 ((Real.exp (4 * ∑' m, isingDiagonalSzegoTerm k m) : ℝ) : ℂ)) := by
  sorry

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

theorem ising_squared_symbol_toeplitz_limit_zero :
    Tendsto
      (fun N : ℕ => (Matrix.of (fun i j : Fin (N + 1) =>
        AddCircle.fourierCoeff (isingSquaredSymbol 0) ((i.val : ℤ) - (j.val : ℤ)))).det)
      atTop (𝓝 (1 : ℂ)) := by
  sorry

end Coelestis.CriticalPhenomena
