import Mathlib

/-!
# CP-06 · Exact finite Toeplitz determinant for the squared Ising symbol

For the rational symbol (1−k z⁻¹)/(1−k z), the Toeplitz coefficients
are (1−k²)kᵈ at d≥0, −k at d=−1, and zero otherwise. Multiplication
on the left by the unit lower-bidiagonal first-difference matrix makes
the matrix upper triangular. The diagonal is 1−k² followed by ones,
so the determinant is exactly 1−k² at every positive size. This is the
Szegő constant for the squared ordered-phase symbol. The determinant
of the physical square-root symbol requires its own analysis.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix

namespace Coelestis.CriticalPhenomena

noncomputable def isingSquaredToeplitz (k : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j.val ≤ i.val then (1 - k ^ 2) * k ^ (i.val - j.val)
    else if j.val = i.val + 1 then -k else 0

private noncomputable def isingSquaredDifference (k : ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - k • Matrix.of (fun i j => if i.val = j.val + 1 then 1 else 0)

theorem ising_squared_toeplitz_det (k : ℝ) (N : ℕ) :
    (isingSquaredToeplitz k (N + 1)).det = 1 - k ^ 2 := by
  sorry

theorem ising_squared_toeplitz_det_ne_zero {k : ℝ} (hk : |k| < 1) (N : ℕ) :
    (isingSquaredToeplitz k (N + 1)).det ≠ 0 := by
  sorry

end Coelestis.CriticalPhenomena
