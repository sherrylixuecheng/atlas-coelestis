import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Tactic

/-!
# QF-04 · A bounded interaction that is not integrable in time has no S-matrix limit

Setting: one level, interaction-picture perturbation equal to the constant real number `v`. The
Dyson evolution from `-T` to `T` is `exp(-2 i v T)`, whose finite-time series converges.
`constant_interaction_no_limit`: for `v ≠ 0` it has no limit as `T → ∞`. So the hypothesis
`∫ ‖V(t)‖ dt < ∞` of the infinite-time statement cannot be replaced by boundedness.

Proof idea: shifting `T` by `π / (2 |v|)` changes the sign, so the limit would be zero, while every
value has norm one.

Catalogue id QF-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter

open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- **QF-04 · No infinite-time limit for a constant interaction.** -/
theorem constant_interaction_no_limit (v : ℝ) (hv : v ≠ 0) :
    ¬ ∃ S : ℂ, Tendsto (fun T : ℝ => Complex.exp ((-(2 * v * T) : ℝ) * Complex.I)) atTop (𝓝 S) := by
  sorry

end Coelestis.QuantumFieldTheory
