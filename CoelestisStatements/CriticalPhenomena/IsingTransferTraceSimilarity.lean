import Mathlib

/-! CP-05 · Trace invariance under a finite transfer-matrix similarity. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

/-- Conjugating a finite matrix by a two-sided inverse preserves its trace. -/
theorem ising_trace_similarity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (hleft : C * B = 1) (hright : B * C = 1) :
    Matrix.trace (B * A * C) = Matrix.trace A := by
  sorry

end Coelestis.CriticalPhenomena
