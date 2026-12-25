import CoelestisStatements.CriticalPhenomena.IsingSquaredSymbolSzego

/-!
# CP-06 · Ordered-phase square root of the diagonal Toeplitz symbol

On the unit momentum circle and for |k|<1, the denominator
a = 1 − k z has positive real part. The continuous branch
obtained from the existing logarithmic symbol is |a|/a,
of modulus one. Its square is the rational symbol used in
the preceding determinant calculation. A correlation
determinant representation and its Szegő limit remain separate.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneOrderedSymbolRoot : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem ising_ordered_symbol_root {k : ℝ} (hk : |k| < 1) (x : AddCircle (1 : ℝ)) :
    let a : ℂ := 1 - (k : ℂ) * AddCircle.fourier 1 x
    Complex.exp (isingDiagonalLogSymbol k x) = (‖a‖ : ℂ) / a ∧
      ‖Complex.exp (isingDiagonalLogSymbol k x)‖ = 1 ∧
      Complex.exp (isingDiagonalLogSymbol k x) ^ 2 = isingSquaredSymbol k x := by
  sorry

end Coelestis.CriticalPhenomena