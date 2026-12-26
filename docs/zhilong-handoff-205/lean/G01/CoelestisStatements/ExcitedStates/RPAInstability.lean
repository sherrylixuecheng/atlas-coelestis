import QM.ManyBody.Response.RingRiccati
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ES-03 · What fails for the Casida equations without stability

The real-frequency theorems assume that `A + B` and `A - B` are positive definite. Two examples
keep `A`, `B` symmetric and `A - B` positive definite. For `A = 0`, `B = -1` the sum `A + B` is
negative definite, the RPA matrix squares to `-1` and has no real eigenvalue. For
`A = 1/2`, `B = -1/2` the sum is zero (only semidefinite), the RPA matrix is nonzero with zero
square and is not diagonalizable. For the adiabatic real-orbital blocks `A = D + K`, `B = K` with
positive orbital-energy differences `D = diag w`, the Casida matrix is
`√D (D + 2K) √D`, the usual working form.

Proof idea: block multiplication; uniqueness of the positive square root.
Not covered: derivation of the blocks from time-dependent density-functional theory.
Catalogue id ES-03.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Matrix
open scoped MatrixOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- With `A = 0`, `B = -1` the RPA matrix is a square root of `-1`. -/
theorem rpa_unstable_sq :
    QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) * QM.ManyBody.rpaMatrix 0 (-1) = -1 := by
  sorry

/-- That matrix has no real eigenvector. -/
theorem rpa_unstable_no_real_eigenvalue (ω : ℝ) (v : m ⊕ m → ℝ)
    (hEig : QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ v = ω • v) : v = 0 := by
  sorry

/-- With `A = 1/2`, `B = -1/2` the RPA matrix squares to zero. -/
theorem rpa_marginal_sq :
    QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) *
      QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) = 0 := by
  sorry

/-- The marginal RPA matrix is nonzero when there is at least one excitation. -/
theorem rpa_marginal_ne_zero [Nonempty m] :
    QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) ≠ 0 := by
  sorry

/-- Working form of the Casida matrix for blocks `A = diag w + K`, `B = K`. -/
theorem casidaMatrix_diagonal_add (w : m → ℝ) (hw : ∀ i, 0 ≤ w i) (K : Matrix m m ℝ) :
    QM.ManyBody.casidaMatrix (diagonal w + K) K =
      diagonal (fun i => Real.sqrt (w i)) * (diagonal w + (2 : ℝ) • K) *
        diagonal (fun i => Real.sqrt (w i)) := by
  sorry

end Coelestis.ExcitedStates
