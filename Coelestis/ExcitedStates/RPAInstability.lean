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
  rw [QM.ManyBody.rpaMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  congr 1 <;> simp

/-- That matrix has no real eigenvector. -/
theorem rpa_unstable_no_real_eigenvalue (ω : ℝ) (v : m ⊕ m → ℝ)
    (hEig : QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ v = ω • v) : v = 0 := by
  have h2 : QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ
      (QM.ManyBody.rpaMatrix (0 : Matrix m m ℝ) (-1) *ᵥ v) = (ω * ω) • v := by
    rw [hEig, mulVec_smul, hEig, smul_smul]
  rw [mulVec_mulVec, rpa_unstable_sq, neg_mulVec, one_mulVec] at h2
  funext i
  have hi := congrFun h2 i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
  have hz : (1 + ω * ω) * v i = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (by nlinarith [mul_self_nonneg ω])

/-- With `A = 1/2`, `B = -1/2` the RPA matrix squares to zero. -/
theorem rpa_marginal_sq :
    QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) *
      QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) = 0 := by
  rw [QM.ManyBody.rpaMatrix, fromBlocks_multiply, ← fromBlocks_zero]
  congr 1 <;> simp

/-- The marginal RPA matrix is nonzero when there is at least one excitation. -/
theorem rpa_marginal_ne_zero [Nonempty m] :
    QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (-((1 / 2 : ℝ) • 1)) ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty m›
  have hi := congrFun (congrFun h (Sum.inl i)) (Sum.inl i)
  norm_num [QM.ManyBody.rpaMatrix] at hi

/-- Working form of the Casida matrix for blocks `A = diag w + K`, `B = K`. -/
theorem casidaMatrix_diagonal_add (w : m → ℝ) (hw : ∀ i, 0 ≤ w i) (K : Matrix m m ℝ) :
    QM.ManyBody.casidaMatrix (diagonal w + K) K =
      diagonal (fun i => Real.sqrt (w i)) * (diagonal w + (2 : ℝ) • K) *
        diagonal (fun i => Real.sqrt (w i)) := by
  have hsq : diagonal (fun i => Real.sqrt (w i)) * diagonal (fun i => Real.sqrt (w i)) =
      diagonal w := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hw i)
  have hpos : (diagonal fun i => Real.sqrt (w i)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Real.sqrt_nonneg _
  have hroot : CFC.sqrt (diagonal w) = diagonal fun i => Real.sqrt (w i) :=
    CFC.sqrt_unique hsq (Matrix.nonneg_iff_posSemidef.mpr hpos)
  have hsum : diagonal w + K + K = diagonal w + (2 : ℝ) • K := by
    rw [two_smul, add_assoc]
  rw [QM.ManyBody.casidaMatrix, add_sub_cancel_right, hroot, hsum]

end Coelestis.ExcitedStates
