import CoelestisStatements.CriticalPhenomena.IsingOrderedSymbolRoot

/-!
# CP-06 · Injectivity of the finite ordered-phase Ising compression

For any finite Fourier window S, multiply a polynomial supported in S
by the actual square-root symbol and retain its S coefficients. This
has zero kernel: the symbol has strictly positive real part, so a zero
output forces the polynomial to vanish. Consecutive windows give the
finite Toeplitz sections. This does not evaluate their determinants or
identify a spin correlation with such a determinant.
-/

set_option autoImplicit false
open AddCircle MeasureTheory
open scoped ComplexConjugate
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneOrderedCompression : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Positive real part for the physical branch, not its square. -/
theorem ising_symbol_accretive {k : ℝ} (hk : |k| < 1) :
    Continuous (fun x => Complex.exp (isingDiagonalLogSymbol k x)) ∧
    ∀ x, 0 < (Complex.exp (isingDiagonalLogSymbol k x)).re := by
  sorry

/-- No nonzero finite trigonometric polynomial is killed by compression
of multiplication by the ordered-phase symbol to its own frequencies. -/
theorem ising_ordered_section_injective {k : ℝ} (hk : |k| < 1)
    (S : Finset ℤ) (c : ℤ → ℂ)
    (P : AddCircle (1 : ℝ) → ℂ)
    (hP : P = ∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ))
    (hzero : ∀ j ∈ S, AddCircle.fourierCoeff
      (fun x => Complex.exp (isingDiagonalLogSymbol k x) * P x) j = 0) :
    ∀ j ∈ S, c j = 0 := by
  sorry

end Coelestis.CriticalPhenomena
