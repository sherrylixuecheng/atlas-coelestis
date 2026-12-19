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
  have hsq : |k ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [mul_nonneg (abs_nonneg k) (sub_nonneg.mpr hk.le)]
  have hSeries := (Real.hasSum_pow_div_log_of_abs_lt_one hsq).mul_left (-(1 : ℝ) / 4)
  convert hSeries using 1
  · ext j
    simp only [isingDiagonalSzegoTerm, pow_mul, Nat.cast_add, Nat.cast_one]
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp [hj.ne']
  · ring

/-- The nonnegative magnetization from ordered-phase clustering of diagonal
correlations satisfying the Szegő limit with its unevaluated Fourier series. -/
theorem yang_magnetization_of_diagonal_szego_limit
    (β J magnetization : ℝ) (diagonalCorrelation : ℕ → ℝ)
    (hOrdered : 1 < Real.sinh (2 * β * J)) (hMagnetization : 0 ≤ magnetization)
    (hSzego : Tendsto diagonalCorrelation atTop
      (𝓝 (Real.exp (∑' j, isingDiagonalSzegoTerm ((Real.sinh (2 * β * J))⁻¹ ^ 2) j))))
    (hCluster : Tendsto diagonalCorrelation atTop (𝓝 (magnetization ^ 2))) :
    magnetization = (1 - (Real.sinh (2 * β * J))⁻¹ ^ 4) ^ (1 / 8 : ℝ) := by
  let k := (Real.sinh (2 * β * J))⁻¹ ^ 2
  have hInv0 : 0 < (Real.sinh (2 * β * J))⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans hOrdered)
  have hInv1 : (Real.sinh (2 * β * J))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hOrdered
  have hk0 : 0 ≤ k := sq_nonneg _
  have hk : |k| < 1 := by
    rw [abs_of_nonneg hk0]
    dsimp only [k]
    nlinarith [mul_pos hInv0 (sub_pos.mpr hInv1)]
  have hBase : 0 < 1 - k ^ 2 := by
    rw [abs_of_nonneg hk0] at hk
    nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk.le)]
  have hSquare := tendsto_nhds_unique hCluster hSzego
  change magnetization ^ 2 = Real.exp (∑' j, isingDiagonalSzegoTerm k j) at hSquare
  rw [(ising_diagonal_szego_hasSum hk).tsum_eq] at hSquare
  have hRoot : 0 < (1 - k ^ 2) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hBase _
  have hRootSq : ((1 - k ^ 2) ^ (1 / 8 : ℝ)) ^ 2 = Real.exp (Real.log (1 - k ^ 2) / 4) := by
    rw [Real.rpow_def_of_pos hBase, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hm : magnetization = (1 - k ^ 2) ^ (1 / 8 : ℝ) := by
    have hProduct : (magnetization - (1 - k ^ 2) ^ (1 / 8 : ℝ)) *
        (magnetization + (1 - k ^ 2) ^ (1 / 8 : ℝ)) = 0 := by
      rw [mul_comm, ← sq_sub_sq, hSquare, hRootSq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right
      (add_pos_of_nonneg_of_pos hMagnetization hRoot).ne')
  have hkPow : k ^ 2 = (Real.sinh (2 * β * J))⁻¹ ^ 4 :=
    (pow_mul _ 2 2).symm
  simpa only [hkPow] using hm

end Coelestis.CriticalPhenomena
