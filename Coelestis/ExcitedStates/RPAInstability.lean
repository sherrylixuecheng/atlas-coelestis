import QM.ManyBody.Response.RingRiccati
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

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

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Matrix
open scoped MatrixOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- With `A = 0`, `B = -1` the RPA matrix is a square root of `-1`. -/
theorem rpa_unstable_sq :
    QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) * QM.ManyBody.rpaMatrix 0 (-1) = -1 := by
  unfold QM.ManyBody.rpaMatrix
  rw [Matrix.fromBlocks_multiply]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, neg_neg, one_mul, mul_one]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

/-- That matrix has no real eigenvector. -/
theorem rpa_unstable_no_real_eigenvalue (ω : ℝ) (v : m ⊕ m → ℝ)
    (hEig : QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ v = ω • v) : v = 0 := by
  have hDouble := congrArg (fun w => QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ w) hEig
  change QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ
    (QM.ManyBody.rpaMatrix 0 (-1) *ᵥ v) = QM.ManyBody.rpaMatrix 0 (-1) *ᵥ (ω • v) at hDouble
  rw [Matrix.mulVec_mulVec, rpa_unstable_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, hEig, smul_smul] at hDouble
  funext i
  have hi := congrFun hDouble i
  change -v i = (ω * ω) * v i at hi
  have hFactor : (1 + ω ^ 2) * v i = 0 := by linear_combination -hi
  exact (mul_eq_zero.mp hFactor).resolve_left (by positivity)

/-- With `A = 1/2`, `B = -1/2` the RPA matrix squares to zero. -/
theorem rpa_marginal_sq :
    QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) *
      QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) = 0 := by
  unfold QM.ManyBody.rpaMatrix
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.smul_mul, Matrix.mul_smul, add_comm]

/-- The marginal RPA matrix is nonzero when there is at least one excitation. -/
theorem rpa_marginal_ne_zero [Nonempty m] :
    QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty m›
  have hij := congrArg (fun A : Matrix (m ⊕ m) (m ⊕ m) ℝ => A (Sum.inl i) (Sum.inl i)) h
  norm_num [QM.ManyBody.rpaMatrix, Matrix.fromBlocks, Matrix.smul_apply, smul_eq_mul] at hij

/-- Working form of the Casida matrix for blocks `A = diag w + K`, `B = K`. -/
theorem casidaMatrix_diagonal_add (w : m → ℝ) (hw : ∀ i, 0 ≤ w i) (K : Matrix m m ℝ) :
    QM.ManyBody.casidaMatrix (diagonal w + K) K =
      diagonal (fun i => Real.sqrt (w i)) * (diagonal w + (2 : ℝ) • K) *
        diagonal (fun i => Real.sqrt (w i)) := by
  have hSqrt : CFC.sqrt (diagonal w) = diagonal (fun i => Real.sqrt (w i)) := by
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (hw i)
    · exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg _))
  rw [QM.ManyBody.casidaMatrix, add_sub_cancel_right, hSqrt]
  congr 2
  rw [two_smul, add_assoc]

end Coelestis.ExcitedStates
