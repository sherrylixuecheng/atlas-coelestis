import Mathlib

/-!
# PP-14 · Finite skew block normal form near a paired crossing

The finite mode space splits into a regular block and a crossing
block. A triangular change of basis of determinant one removes
the skew off-diagonal coupling and leaves the skew Schur complement
on the crossing block. For a two-dimensional crossing space this
complement is determined by one real signed coefficient, the
finite-dimensional ingredient of the Pfaffian sign argument.
Constructing the finite crossing reduction of the continuum
Dirac family and computing its mod-two index are separate.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix

namespace Coelestis.ParticlePhysics

theorem su2_skew_block_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (B : Matrix ι ι ℝ) [Invertible B] (D : Matrix κ κ ℝ)
    (C : Matrix ι κ ℝ) (hB : Bᵀ = -B) (hD : Dᵀ = -D) :
    let K := -(⅟ B * C)
    let P := fromBlocks (1 : Matrix ι ι ℝ) K 0 (1 : Matrix κ κ ℝ)
    let Q := D - Cᵀ * K
    P.det = 1 ∧
      Pᵀ * fromBlocks B C (-Cᵀ) D * P = fromBlocks B 0 0 Q ∧
      Qᵀ = -Q := by
  dsimp only
  let K := -(⅟ B * C)
  let P := fromBlocks (1 : Matrix ι ι ℝ) K 0 (1 : Matrix κ κ ℝ)
  let Q := D - Cᵀ * K
  have hBK : B * K = -C := by
    dsimp only [K]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  have hKB : Kᵀ * B = Cᵀ := by
    have h := congrArg Matrix.transpose hBK
    rw [Matrix.transpose_mul, hB, Matrix.transpose_neg, Matrix.mul_neg] at h
    exact neg_injective h
  have hKP : Kᵀ * C = -(Cᵀ * K) := by
    calc
      _ = Kᵀ * (-(B * K)) := by rw [hBK, neg_neg]
      _ = _ := by rw [Matrix.mul_neg, ← Matrix.mul_assoc, hKB]
  have hPi : P.det = 1 := by simp [P, Matrix.det_fromBlocks_zero₂₁]
  have hP : Pᵀ * fromBlocks B C (-Cᵀ) D * P = fromBlocks B 0 0 Q := by
    dsimp only [P]
    rw [Matrix.mul_assoc, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Q, hBK, hKB, sub_eq_add_neg, Matrix.neg_mul, add_comm]
  have hQ : Qᵀ = -Q := by
    change (D - Cᵀ * K)ᵀ = -(D - Cᵀ * K)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hD, hKP]
    abel
  exact ⟨hPi, hP, hQ⟩

theorem su2_skew_two_signed_coefficient (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Qᵀ = -Q) : Q = !![0, Q 0 1; -(Q 0 1), 0] := by
  have h (i j : Fin 2) : Q j i = -Q i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hQ
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith [h 0 0, h 1 1, h 0 1]

theorem su2_skew_two_diagonal_zero (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Qᵀ = -Q) : Q 0 0 = 0 ∧ Q 1 1 = 0 := by
  have h (i : Fin 2) : Q i i = -Q i i := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i i) hQ
  constructor <;> linarith [h 0, h 1]

end Coelestis.ParticlePhysics
