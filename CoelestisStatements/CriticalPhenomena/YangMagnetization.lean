import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

/-!
# Evaluation of the ordered-phase Szegő constant for the Ising magnetization (CP-06)

For the zero-field isotropic square-lattice Ising ferromagnet write
`s = sinh (2 β J)` and `k = s⁻¹ ^ 2`. The ordered phase has `s > 1`.
The diagonal Toeplitz symbol is the square root of the quotient of
`1 - k exp(-iθ)` and `1 - k exp(iθ)`. Its logarithm has zero mean; at
each positive index `m`, its two opposite Fourier coefficients have
opposite signs and magnitude `k^m/(2m)`. The product weighted by `m`
is therefore `-k^(2m)/(4m)`.

The proof sums these terms using the power series of the real logarithm.
For a diagonal correlation sequence satisfying the unevaluated Szegő
limit and pure-phase clustering, uniqueness of the limit gives the square
of the magnetization. Positivity selects the nonnegative root. The Ising
correlation determinant representation, justification of the strong
Szegő limit and construction and clustering of the pure phase are
inputs to this endpoint of the calculation.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- The weighted product of the two opposite log-symbol Fourier coefficients at index
`m = j + 1` for the diagonal Ising correlation. -/
noncomputable def isingDiagonalSzegoTerm (k : ℝ) (j : ℕ) : ℝ :=
  -(k ^ (2 * (j + 1))) / (4 * (j + 1 : ℕ))

/-- The unevaluated log-Szegő series sums to one quarter of `log (1 - k^2)`. -/
theorem ising_diagonal_szego_hasSum {k : ℝ} (hk : |k| < 1) :
    HasSum (isingDiagonalSzegoTerm k) (Real.log (1 - k ^ 2) / 4) := by
  sorry

/-- The nonnegative magnetization from ordered-phase clustering of diagonal
correlations satisfying the Szegő limit with its unevaluated Fourier series. -/
theorem yang_magnetization_of_diagonal_szego_limit
    (β J magnetization : ℝ) (diagonalCorrelation : ℕ → ℝ)
    (hOrdered : 1 < Real.sinh (2 * β * J)) (hMagnetization : 0 ≤ magnetization)
    (hSzego : Tendsto diagonalCorrelation atTop
      (𝓝 (Real.exp (∑' j, isingDiagonalSzegoTerm ((Real.sinh (2 * β * J))⁻¹ ^ 2) j))))
    (hCluster : Tendsto diagonalCorrelation atTop (𝓝 (magnetization ^ 2))) :
    magnetization = (1 - (Real.sinh (2 * β * J))⁻¹ ^ 4) ^ (1 / 8 : ℝ) := by
  sorry

end Coelestis.CriticalPhenomena
