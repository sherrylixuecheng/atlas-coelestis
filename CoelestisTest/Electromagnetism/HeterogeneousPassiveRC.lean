import Coelestis.Electromagnetism.HeterogeneousPassiveRC

/-!
Tests for `Coelestis.Electromagnetism.HeterogeneousPassiveRC` (catalogue id EL-39).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- Known answer: a cell of capacitance `2`, leak `1`, one unit above rest drifts at `-1/2`. -/
example : unequalCellDrift ![2] ![1] (fun _ _ => 0) 0 (fun _ => 1) 0 = -1 / 2 := by
  norm_num [unequalCellDrift]

/-- With capacitances `1`, `2` and equal leaks no rate `κ` satisfies the necessary condition. -/
example : ¬ ∃ κ : ℝ, (1 : ℝ) = κ * 1 ∧ (1 : ℝ) = κ * 2 := by
  rintro ⟨κ, h1, h2⟩
  linarith

end Coelestis.Electromagnetism.Test
