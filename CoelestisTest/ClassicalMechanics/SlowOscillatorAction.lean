import Coelestis.ClassicalMechanics.SlowOscillatorAction

/-!
Tests for `Coelestis.ClassicalMechanics.SlowOscillatorAction` (catalogue id CM-23).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics

/-- Known answer: at unit frequency, `(q, p) = (1, 1)` has action `1`; the bound `|q p| ≤ J` is
attained. -/
example : oscillatorAction 1 1 1 = 1 := by
  norm_num [oscillatorAction]

/-- Non-vacuity: constant frequency, the state at rest, zero bounds. -/
example : |oscillatorAction 1 0 0 - oscillatorAction 1 0 0| ≤
    (0 * (1 + 3 * Real.exp (2 * 0 * 1)) + 3 * 0 * 1 * Real.exp (2 * 0 * 1)) *
      oscillatorAction 1 0 0 := by
  have h := slow_oscillator_action_drift (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (b := 0) (c := 0) (τ := 1)
    (fun _ => one_pos) (fun t => hasDerivAt_const t 1) (fun t => hasDerivAt_const t 0)
    (fun _ => by norm_num) (fun t => hasDerivAt_const t 0)
    (fun t => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by norm_num))
    (fun _ _ => by norm_num) (by norm_num) (fun _ _ => by norm_num) zero_le_one
  exact h

/-- The zero-frequency obstruction applies for a large constant. -/
example : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 := by
  obtain ⟨ε, h0, h1, -⟩ := zero_frequency_drift 1000 1 one_pos
  exact ⟨ε, h0, h1⟩

end Coelestis.ClassicalMechanics.Test
