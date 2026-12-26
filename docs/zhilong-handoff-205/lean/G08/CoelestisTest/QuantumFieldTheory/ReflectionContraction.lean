import Coelestis.QuantumFieldTheory.ReflectionContraction

/-! Tests for QF-14. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Non-vacuity: `f t = exp (-t)` satisfies every hypothesis with bound one. -/
example (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ Real.exp (-0) := by
  refine reflection_contraction (fun s => Real.exp (-s)) 1 (fun s _ => (Real.exp_pos _).le)
    (fun s hs => Real.exp_le_one_iff.2 (by linarith)) (fun s _ => ?_) t ht
  change Real.exp (-s) ^ 2 ≤ Real.exp (-0) * Real.exp (-(2 * s))
  rw [← Real.exp_add, ← Real.exp_natCast_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

end Coelestis.QuantumFieldTheory
