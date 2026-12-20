import Coelestis.VibrationRotation.MorseBoundStates
import Coelestis.VibrationRotation.MorseGroundMode

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

/-- Witness: at depth `λ = 2` the level `n = 1` satisfies `n < λ - 1/2`, and the
nonvanishing, energy, decay and `L²` conclusions hold together. -/
example : (∃ x, morseLevel 2 1 (2 - 1 / 2) x ≠ 0) ∧
    (2 : ℝ) ^ 2 - (2 - 1 / 2 - ((1 : ℕ) : ℝ)) ^ 2 < 2 ^ 2 ∧
    Tendsto (morseLevel 2 1 (2 - 1 / 2)) atTop (𝓝 0) ∧
    Tendsto (morseLevel 2 1 (2 - 1 / 2)) atBot (𝓝 0) ∧
    MeasureTheory.MemLp (morseLevel 2 1 (2 - 1 / 2)) 2 MeasureTheory.volume := by
  have hB : ((1 : ℕ) : ℝ) < 2 - 1 / 2 := by norm_num
  exact ⟨morse_bound_state_ne_zero hB, morse_bound_state_energy_lt hB,
    (morse_bound_state_decay hB).1, (morse_bound_state_decay hB).2,
    morse_bound_state_memLp hB⟩

/-- Known answer: the ground level is the VR-16 Morse ground-mode profile. -/
example (depth : ℝ) : morseLevel depth 0 (depth - 1 / 2) = morseGroundMode depth := rfl

/-- Known answer: the ground energy is `λ - 1/4`, as in VR-16. -/
example (depth x : ℝ) :
    -(deriv (deriv (morseLevel depth 0 (depth - 1 / 2))) x)
      + depth ^ 2 * (1 - Real.exp (-x)) ^ 2 * morseLevel depth 0 (depth - 1 / 2) x
        = (depth - 1 / 4) * morseLevel depth 0 (depth - 1 / 2) x := by
  have h := morse_bound_state_eigen depth 0 x
  push_cast at h
  linear_combination h

/-- Known answer: the energies equal the Morse term formula `2λ(n + 1/2) - (n + 1/2)²`. -/
example (depth : ℝ) (n : ℕ) :
    depth ^ 2 - (depth - 1 / 2 - n) ^ 2 = 2 * depth * (n + 1 / 2) - (n + 1 / 2) ^ 2 := by
  ring

/-- Known answer: the first excited level is
`exp(-(α - 1)x - βe^{-x}) (2α - 1 - 2βe^{-x})`. -/
example (β α x : ℝ) :
    morseLevel β 1 α x
      = Real.exp (-(α - 1) * x - β * Real.exp (-x)) * (2 * α - 1 - 2 * β * Real.exp (-x)) := by
  have hU : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hg : HasDerivAt (fun y : ℝ => -(α - 1) * y - β * Real.exp (-y))
      (-(α - 1) * 1 - β * -Real.exp (-x)) x :=
    ((hasDerivAt_id' x).const_mul (-(α - 1))).sub (hU.const_mul β)
  show -deriv (fun y : ℝ => Real.exp (-(α - 1) * y - β * Real.exp (-y))) x
      + (α - β * Real.exp (-x)) * Real.exp (-(α - 1) * x - β * Real.exp (-x)) = _
  rw [hg.exp.deriv]
  ring

/-- Known answer: the first excited level of depth `λ = 2` has energy `2² - (1/2)² = 15/4`. -/
example (x : ℝ) :
    -(deriv (deriv (morseLevel 2 1 (2 - 1 / 2))) x)
      + 2 ^ 2 * (1 - Real.exp (-x)) ^ 2 * morseLevel 2 1 (2 - 1 / 2) x
        = 15 / 4 * morseLevel 2 1 (2 - 1 / 2) x := by
  have h := morse_bound_state_eigen 2 1 x
  push_cast at h
  linear_combination h

end Coelestis.VibrationRotation
