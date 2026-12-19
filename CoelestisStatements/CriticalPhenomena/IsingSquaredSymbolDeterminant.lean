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

private theorem ising_squared_difference_succ (k : ℝ) (N : ℕ)
    (i : Fin N) (j : Fin (N + 1)) :
    (isingSquaredDifference k (N + 1) * isingSquaredToeplitz k (N + 1)) i.succ j =
      isingSquaredToeplitz k (N + 1) i.succ j -
        k * isingSquaredToeplitz k (N + 1) i.castSucc j := by
  sorry

private theorem ising_squared_difference_zero (k : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    (isingSquaredDifference k (N + 1) * isingSquaredToeplitz k (N + 1)) 0 j =
      isingSquaredToeplitz k (N + 1) 0 j := by
  sorry

theorem ising_squared_toeplitz_det (k : ℝ) (N : ℕ) :
    (isingSquaredToeplitz k (N + 1)).det = 1 - k ^ 2 := by
  sorry
end Coelestis.CriticalPhenomena
