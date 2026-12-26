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

/-- Odd weighted commutator moments vanish for every `B`, symmetric or not. -/
theorem weightedMoment_odd_eq_zero {D H : Matrix n n ℂ} (hComm : D * H = H * D)
    (B : Matrix n n ℂ) {k : ℕ} (hk : Odd k) : weightedMoment D H B k = 0 := by
  sorry

/-- `1 + σ_y`, Hermitian and not symmetric. -/
def shiftedPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; Complex.I, 1]

/-- Without symmetry of `B` the order-zero moment is not invariant under transposition. -/
theorem weightedMoment_transpose_needs_symmetric :
    weightedMoment shiftedPauliY 0 shiftedPauliY 0 = 16 ∧
      weightedMoment shiftedPauliYᵀ 0ᵀ shiftedPauliY 0 = 0 := by
  sorry

end Coelestis.QuantumDynamics
