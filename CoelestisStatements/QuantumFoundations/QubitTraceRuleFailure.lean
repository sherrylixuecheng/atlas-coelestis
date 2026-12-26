import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QM-01 · Projection additivity does not force the trace rule in dimension two

On orthogonal projections of a two-level system take the weight
`(p + q + (p - q)³) / 2`, where `p`, `q` are the real parts of the diagonal entries. For a
rank-one projection with Bloch vector `n` this is `(1 + n_z³) / 2`. It is nonnegative, normalized
and additive on mutually orthogonal projections, but no matrix `ρ` represents it as
`Re tr (ρ P)`. Hence the trace form of the Born rule cannot be derived from projection
additivity in dimension two; effects (generalized measurements) or dimension at least three are
needed.

Proof idea: a `2 × 2` idempotent is `0`, `1` or has unit trace. Two orthogonal unit-trace
idempotents add to an idempotent of trace two, which is `1`, so their Bloch `z` components are
opposite and the odd cube cancels. Four rational projections contradict linearity.

Not covered: the positive theorem for effects, and Gleason's theorem.
Catalogue id QM-01.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Matrix

/-- The weight `(p + q + (p - q)³) / 2` of the two real diagonal parts. -/
noncomputable def cubicWeight (P : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((P 0 0).re + (P 1 1).re + ((P 0 0).re - (P 1 1).re) ^ 3) / 2

/-- The weight is normalized. -/
theorem cubicWeight_one : cubicWeight 1 = 1 := by
  sorry

/-- The weight is nonnegative on orthogonal projections. -/
theorem cubicWeight_nonneg {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : P.IsHermitian) (hIdem : P * P = P) : 0 ≤ cubicWeight P := by
  sorry

/-- The weight is additive on mutually orthogonal idempotents. -/
theorem cubicWeight_add {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    cubicWeight (P + Q) = cubicWeight P + cubicWeight Q := by
  sorry

/-- No matrix represents the weight by the trace rule on orthogonal projections. -/
theorem cubicWeight_not_trace_rule :
    ¬ ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      P.IsHermitian → P * P = P → cubicWeight P = (ρ * P).trace.re := by
  sorry

end Coelestis.QuantumFoundations
