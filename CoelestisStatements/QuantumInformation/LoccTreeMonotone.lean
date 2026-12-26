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
  sorry

/-- The largest squared Schmidt coefficient does not decrease on average under any finite LOCC
protocol. -/
theorem LOCCTree.norm_sq_le_leafSum (T : LOCCTree m n) (Ψ : Matrix m n ℂ) :
    ‖Ψ‖ ^ 2 ≤ T.leafSum (fun Φ => ‖Φ‖ ^ 2) Ψ := by
  sorry

/-- The total weight of the leaves is the weight of the initial state. -/
theorem LOCCTree.leafSum_trace (T : LOCCTree m n) (Ψ : Matrix m n ℂ) :
    T.leafSum (fun Φ => (Φᴴ * Φ).trace.re) Ψ = (Ψᴴ * Ψ).trace.re := by
  sorry

end Coelestis.QuantumInformation
