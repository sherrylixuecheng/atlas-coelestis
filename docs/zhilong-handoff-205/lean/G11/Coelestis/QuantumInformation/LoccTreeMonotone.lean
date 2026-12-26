import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# QI-16 · Monotones along a finite adaptive LOCC tree

A bipartite pure state is its coefficient matrix `Ψ`. Alice's Kraus operator acts as `M * Ψ` and
Bob's as `Ψ * Nᵀ`; the operator used at a node may depend on all previous outcomes. A function that
does not decrease on average at each complete local measurement satisfies the same inequality for
the whole tree. The two instances are the squared operator norm (the largest squared Schmidt
coefficient, unnormalized) and the squared Frobenius norm, which is conserved: total probability.

This is the `k = 1` case and the normalization of the majorization converse in Nielsen's theorem.
The Ky Fan sums for general `k` need the variational formula and are not formalized here.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A finite adaptive protocol of complete local measurements. -/
inductive LOCCTree (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] : Type
  | leaf : LOCCTree m n
  | alice {k : ℕ} (M : Fin k → Matrix m m ℂ) (hComplete : ∑ j, (M j)ᴴ * M j = 1)
      (next : Fin k → LOCCTree m n) : LOCCTree m n
  | bob {k : ℕ} (N : Fin k → Matrix n n ℂ) (hComplete : ∑ j, (N j)ᴴ * N j = 1)
      (next : Fin k → LOCCTree m n) : LOCCTree m n

/-- Sum of `f` over the unnormalized leaf states of the protocol started at `Ψ`. -/
noncomputable def LOCCTree.leafSum (f : Matrix m n ℂ → ℝ) : LOCCTree m n → Matrix m n ℂ → ℝ
  | .leaf, Ψ => f Ψ
  | .alice M _ next, Ψ => ∑ j, (next j).leafSum f (M j * Ψ)
  | .bob N _ next, Ψ => ∑ j, (next j).leafSum f (Ψ * (N j)ᵀ)

/-- A one-step average monotone is a monotone of the whole tree. -/
theorem LOCCTree.le_leafSum (f : Matrix m n ℂ → ℝ)
    (hAlice : ∀ (k : ℕ) (M : Fin k → Matrix m m ℂ), ∑ j, (M j)ᴴ * M j = 1 →
      ∀ Ψ, f Ψ ≤ ∑ j, f (M j * Ψ))
    (hBob : ∀ (k : ℕ) (N : Fin k → Matrix n n ℂ), ∑ j, (N j)ᴴ * N j = 1 →
      ∀ Ψ, f Ψ ≤ ∑ j, f (Ψ * (N j)ᵀ))
    (T : LOCCTree m n) (Ψ : Matrix m n ℂ) : f Ψ ≤ T.leafSum f Ψ := by
  induction T generalizing Ψ with
  | leaf => exact le_rfl
  | alice M hComplete next ih =>
      exact (hAlice _ M hComplete Ψ).trans (Finset.sum_le_sum fun j _ => ih j _)
  | bob N hComplete next ih =>
      exact (hBob _ N hComplete Ψ).trans (Finset.sum_le_sum fun j _ => ih j _)

private lemma alice_gram {k : ℕ} (M : Fin k → Matrix m m ℂ) (hM : ∑ j, (M j)ᴴ * M j = 1)
    (Ψ : Matrix m n ℂ) : Ψᴴ * Ψ = ∑ j, (M j * Ψ)ᴴ * (M j * Ψ) := by
  calc Ψᴴ * Ψ = Ψᴴ * (∑ j, (M j)ᴴ * M j) * Ψ := by rw [hM, Matrix.mul_one]
    _ = ∑ j, (M j * Ψ)ᴴ * (M j * Ψ) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma bob_gram {k : ℕ} (N : Fin k → Matrix n n ℂ) (hN : ∑ j, (N j)ᴴ * N j = 1)
    (Ψ : Matrix m n ℂ) : Ψ * Ψᴴ = ∑ j, (Ψ * (N j)ᵀ) * (Ψ * (N j)ᵀ)ᴴ := by
  have hT : ∑ j, (N j)ᵀ * (N j)ᵀᴴ = 1 := by
    have h := congrArg Matrix.transpose hN
    rw [Matrix.transpose_sum, Matrix.transpose_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_mul]
    rfl
  calc Ψ * Ψᴴ = Ψ * (∑ j, (N j)ᵀ * (N j)ᵀᴴ) * Ψᴴ := by rw [hT, Matrix.mul_one]
    _ = ∑ j, (Ψ * (N j)ᵀ) * (Ψ * (N j)ᵀ)ᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma norm_sq_eq_gram (Ψ : Matrix m n ℂ) : ‖Ψ‖ ^ 2 = ‖Ψᴴ * Ψ‖ := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

private lemma norm_sq_eq_cogram (Ψ : Matrix m n ℂ) : ‖Ψ‖ ^ 2 = ‖Ψ * Ψᴴ‖ := by
  have h := norm_sq_eq_gram Ψᴴ
  rwa [Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_conjTranspose] at h

/-- The largest squared Schmidt coefficient does not decrease on average under any finite LOCC
protocol. -/
theorem LOCCTree.norm_sq_le_leafSum (T : LOCCTree m n) (Ψ : Matrix m n ℂ) :
    ‖Ψ‖ ^ 2 ≤ T.leafSum (fun Φ => ‖Φ‖ ^ 2) Ψ := by
  refine T.le_leafSum (fun Φ => ‖Φ‖ ^ 2) ?_ ?_ Ψ
  · intro k M hM Ψ
    change ‖Ψ‖ ^ 2 ≤ ∑ j, ‖M j * Ψ‖ ^ 2
    simp_rw [norm_sq_eq_gram]
    rw [alice_gram M hM Ψ]
    exact norm_sum_le _ _
  · intro k N hN Ψ
    change ‖Ψ‖ ^ 2 ≤ ∑ j, ‖Ψ * (N j)ᵀ‖ ^ 2
    simp_rw [norm_sq_eq_cogram]
    rw [bob_gram N hN Ψ]
    exact norm_sum_le _ _

/-- The total weight of the leaves is the weight of the initial state. -/
theorem LOCCTree.leafSum_trace (T : LOCCTree m n) (Ψ : Matrix m n ℂ) :
    T.leafSum (fun Φ => (Φᴴ * Φ).trace.re) Ψ = (Ψᴴ * Ψ).trace.re := by
  induction T generalizing Ψ with
  | leaf => rfl
  | alice M hComplete next ih =>
      simp only [LOCCTree.leafSum, ih]
      rw [alice_gram M hComplete Ψ, Matrix.trace_sum, Complex.re_sum]
  | bob N hComplete next ih =>
      simp only [LOCCTree.leafSum, ih]
      rw [Matrix.trace_mul_comm Ψᴴ Ψ, bob_gram N hComplete Ψ, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.trace_mul_comm]

end Coelestis.QuantumInformation
