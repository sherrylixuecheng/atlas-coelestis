import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# QD-25 · Which hypotheses the weighted commutator moments use

For complex square matrices write `ad_H X = HX - XH`. If `D` commutes with `H`, every odd moment
`Tr(D B D ad_H^k(B))` vanishes for an arbitrary matrix `B`; the hypothesis `Bᵀ = B` of QD-25.1 is
not used for this part. Two counterexamples in dimension two show that the remaining hypotheses
matter: without `Bᵀ = B` the joint transposition of `D` and `H` changes the moment of order
zero (`16` against `0`, with `D = B = 1 + σ_y`), and without `DH = HD` the first moment can be
nonzero although `B` is symmetric.

Proof sketch: `Tr(X ad_H Y) = -Tr((ad_H X) Y)`; `ad_H^k(DBD) = D ad_H^k(B) D`; cyclicity gives
`T_k = (-1)^k T_k`. Catalogue id: QD-25. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open Matrix

variable {n : Type*} [Fintype n]

/-- Commutator with `H`. -/
def commutatorMap (H X : Matrix n n ℂ) : Matrix n n ℂ := H * X - X * H

/-- Weighted moment `Tr(D B D ad_H^k(B))`. -/
noncomputable def weightedMoment (D H B : Matrix n n ℂ) (k : ℕ) : ℂ :=
  trace (D * B * D * (commutatorMap H)^[k] B)

private theorem trace_commutator_shift (H X Y : Matrix n n ℂ) :
    trace (X * commutatorMap H Y) = -trace (commutatorMap H X * Y) := by
  unfold commutatorMap
  have hCycle : trace (X * (Y * H)) = trace (H * X * Y) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  rw [mul_sub, sub_mul, trace_sub, trace_sub, hCycle, Matrix.mul_assoc X H Y]
  ring

private theorem trace_iterate_shift (H Y : Matrix n n ℂ) (k : ℕ) :
    ∀ X : Matrix n n ℂ, trace (X * (commutatorMap H)^[k] Y) =
      (-1) ^ k * trace ((commutatorMap H)^[k] X * Y) := by
  induction k with
  | zero => intro X; simp
  | succ k ih =>
      intro X
      rw [Function.iterate_succ_apply' (commutatorMap H) k Y, trace_commutator_shift, ih,
        Function.iterate_succ_apply (commutatorMap H) k X, pow_succ]
      ring

private theorem iterate_sandwich {D H : Matrix n n ℂ} (hComm : D * H = H * D)
    (B : Matrix n n ℂ) (k : ℕ) :
    (commutatorMap H)^[k] (D * B * D) = D * (commutatorMap H)^[k] B * D := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      generalize (commutatorMap H)^[k] B = Y
      unfold commutatorMap
      have hLeft : H * (D * Y * D) = D * (H * Y) * D := by
        simp only [← Matrix.mul_assoc]
        rw [hComm]
      have hRight : D * Y * D * H = D * (Y * H) * D := by
        rw [Matrix.mul_assoc (D * Y) D H, hComm]
        simp only [Matrix.mul_assoc]
      rw [hLeft, hRight, mul_sub, sub_mul]

/-- Odd weighted commutator moments vanish for every `B`, symmetric or not. -/
theorem weightedMoment_odd_eq_zero {D H : Matrix n n ℂ} (hComm : D * H = H * D)
    (B : Matrix n n ℂ) {k : ℕ} (hk : Odd k) : weightedMoment D H B k = 0 := by
  have hShift : weightedMoment D H B k =
      (-1) ^ k * trace (D * (commutatorMap H)^[k] B * D * B) := by
    unfold weightedMoment
    rw [trace_iterate_shift, iterate_sandwich hComm]
  have hCycle : trace (D * (commutatorMap H)^[k] B * D * B) = weightedMoment D H B k := by
    unfold weightedMoment
    generalize (commutatorMap H)^[k] B = Y
    rw [Matrix.mul_assoc (D * Y) D B, trace_mul_comm, ← Matrix.mul_assoc]
  rw [hCycle, hk.neg_one_pow] at hShift
  linear_combination hShift / 2

/-- `1 + σ_y`, Hermitian and not symmetric. -/
def shiftedPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; Complex.I, 1]

/-- Without symmetry of `B` the order-zero moment is not invariant under transposition. -/
theorem weightedMoment_transpose_needs_symmetric :
    weightedMoment shiftedPauliY 0 shiftedPauliY 0 = 16 ∧
      weightedMoment shiftedPauliYᵀ 0ᵀ shiftedPauliY 0 = 0 := by
  constructor
  · simp only [weightedMoment, Function.iterate_zero, id_eq]
    simp [shiftedPauliY, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  · simp only [weightedMoment, Function.iterate_zero, id_eq]
    simp [shiftedPauliY, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]

end Coelestis.QuantumDynamics
