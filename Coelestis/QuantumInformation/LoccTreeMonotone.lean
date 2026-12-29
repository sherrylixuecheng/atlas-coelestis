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

Proof by GPT-6.2 Sol medium.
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
  | @alice k M hComplete next ih =>
    exact (hAlice k M hComplete Ψ).trans (Finset.sum_le_sum (fun j _ => ih j (M j * Ψ)))
  | @bob k N hComplete next ih =>
    exact (hBob k N hComplete Ψ).trans (Finset.sum_le_sum (fun j _ => ih j (Ψ * (N j)ᵀ)))

private theorem locc_alice_gram {k : ℕ} (M : Fin k → Matrix m m ℂ)
    (hComplete : ∑ j, (M j)ᴴ * M j = 1) (Φ : Matrix m n ℂ) :
    ∑ j, (M j * Φ)ᴴ * (M j * Φ) = Φᴴ * Φ := by
  calc
    _ = Φᴴ * (∑ j, (M j)ᴴ * M j) * Φ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hComplete, Matrix.mul_one]

private theorem locc_bob_gram {k : ℕ} (N : Fin k → Matrix n n ℂ)
    (hComplete : ∑ j, (N j)ᴴ * N j = 1) (Φ : Matrix m n ℂ) :
    ∑ j, (Φ * (N j)ᵀ) * (Φ * (N j)ᵀ)ᴴ = Φ * Φᴴ := by
  have hTranspose : ∑ j, (N j)ᵀ * ((N j)ᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hComplete
    simpa only [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose] using h
  calc
    _ = Φ * (∑ j, (N j)ᵀ * ((N j)ᵀ)ᴴ) * Φᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hTranspose, Matrix.mul_one]

/-- The largest squared Schmidt coefficient does not decrease on average under any finite LOCC
protocol. -/
theorem LOCCTree.norm_sq_le_leafSum (T : LOCCTree m n) (Ψ : Matrix m n ℂ) :
    ‖Ψ‖ ^ 2 ≤ T.leafSum (fun Φ => ‖Φ‖ ^ 2) Ψ := by
  apply LOCCTree.le_leafSum (fun Φ => ‖Φ‖ ^ 2) _ _ T Ψ
  · intro k M hComplete Φ
    have hSum := norm_sum_le Finset.univ (fun j => (M j * Φ)ᴴ * (M j * Φ))
    simpa only [locc_alice_gram M hComplete Φ, Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] using hSum
  · intro k N hComplete Φ
    have hSum := norm_sum_le Finset.univ (fun j => (Φ * (N j)ᵀ) * (Φ * (N j)ᵀ)ᴴ)
    have gram_norm (A : Matrix m n ℂ) : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← pow_two] using
        (Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ)
    simpa only [locc_bob_gram N hComplete Φ, gram_norm] using hSum

/-- The total weight of the leaves is the weight of the initial state. -/
theorem LOCCTree.leafSum_trace (T : LOCCTree m n) (Ψ : Matrix m n ℂ) :
    T.leafSum (fun Φ => (Φᴴ * Φ).trace.re) Ψ = (Ψᴴ * Ψ).trace.re := by
  induction T generalizing Ψ with
  | leaf => rfl
  | alice M hComplete next ih =>
    simp only [LOCCTree.leafSum, ih]
    rw [← Complex.re_sum, ← Matrix.trace_sum, locc_alice_gram M hComplete Ψ]
  | bob N hComplete next ih =>
    simp only [LOCCTree.leafSum, ih]
    simp_rw [Matrix.trace_mul_comm (Matrix.conjTranspose _)]
    rw [← Complex.re_sum, ← Matrix.trace_sum, locc_bob_gram N hComplete Ψ]

end Coelestis.QuantumInformation
