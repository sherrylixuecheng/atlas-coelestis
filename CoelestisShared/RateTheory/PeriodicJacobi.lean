import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Ring

/-!
# RT-13 · The periodic (cyclic) Jacobi fluctuation matrix and its symmetry

Shared, fully proved definitions and lemma for RT-13 (periodic Gel'fand–Yaglom), imported by both
`Coelestis.RateTheory.InstantonPeriodicGY` and its `CoelestisStatements` twin.

They live here because the proof `periodicJacobi_isHermitian` appears inside the statements of
`periodic_primedDet_eq_limit` and of the RT-13 continuum-limit and assembly theorems (as
`(periodicJacobi_isHermitian …).eigenvalues` and `primedDet (periodicJacobi_isHermitian …)`). The
comparator compares such embedded proofs constant by constant, so the lemma, its proof closure
and the definitions it mentions must be one copy on both sides. Names, statements and
definitions are unchanged from the reviewed statement file.

Contents (setting as in `InstantonPeriodicGY`):
* `cyclicTridiag`: the cyclic tridiagonal `n × n` matrix with diagonal `d`, off-diagonal and
  corner entries `b`.
* `periodicJacobiMatrix`: the periodic fluctuation matrix of `−m d²/dτ² + W` with `n` beads at
  `τ_k = (k + 1)Δτ`.
* `periodicJacobi_isHermitian`: that matrix is symmetric.

Proof sketch: entrywise, the index conditions defining `cyclicTridiag` are symmetric in `i, j`.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.RateTheory

/-- The cyclic (periodic) tridiagonal `n × n` matrix: diagonal `d 0, …, d (n − 1)`, constant
off-diagonal `b`, and corner entries `b` at `(0, n − 1)` and `(n − 1, 0)`. -/
def cyclicTridiag (n : ℕ) (d : ℕ → ℝ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = j then d i else
    if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n) ∨
      ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = n) then b else 0

/-- Case analysis on `Fin` index conditions. -/
local macro "fin_ifs" : tactic => `(tactic| (split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false, false_and, and_false] at *; omega) | (ring_nf; done) | (congr 1; omega) | (simp_all; done) | (exfalso; simp_all; omega) | (simp_all; ring_nf; done)))

/-- The periodic fluctuation matrix of `−m d²/dτ² + W` with `n` beads at `τ_k = (k + 1)Δτ`. -/
noncomputable def periodicJacobiMatrix (n : ℕ) (m Δ : ℝ) (W : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cyclicTridiag n (fun k => 2 * m / Δ ^ 2 + W ((k + 1) * Δ)) (-(m / Δ ^ 2))

/-- The periodic fluctuation matrix is symmetric. -/
theorem periodicJacobi_isHermitian (n : ℕ) (m Δ : ℝ) (W : ℝ → ℝ) :
    (periodicJacobiMatrix n m Δ W).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [star_trivial, periodicJacobiMatrix, cyclicTridiag]
  fin_ifs

end Coelestis.RateTheory
