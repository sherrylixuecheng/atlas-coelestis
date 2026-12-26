import Coelestis.QuantumFieldTheory.ConstantInteractionNoSMatrix

/-! Tests for QF-04. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The hypothesis `v ≠ 0` matters: for `v = 0` the limit exists and equals one. -/
example : Tendsto (fun T : ℝ => Complex.exp ((-(2 * 0 * T) : ℝ) * Complex.I)) atTop (𝓝 1) := by
  simp

/-- Instance `v = 1`. -/
example : ¬ ∃ S : ℂ,
    Tendsto (fun T : ℝ => Complex.exp ((-(2 * 1 * T) : ℝ) * Complex.I)) atTop (𝓝 S) :=
  constant_interaction_no_limit 1 one_ne_zero

end Coelestis.QuantumFieldTheory
