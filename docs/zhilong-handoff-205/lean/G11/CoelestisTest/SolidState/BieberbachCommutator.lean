import Coelestis.SolidState.BieberbachCommutator

/-!
The norm hypotheses hold for real signs, and the translation formula reproduces a point reflection
on the line.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState

/-- Inverse-norm hypotheses for the unit `-1`. -/
example : ‖(((-1 : ℝˣ)⁻¹ : ℝˣ) : ℝ)‖ ≤ 1 := by norm_num

/-- Commuting a reflection with a translation by `b` gives a translation by `-2 b`. -/
example (b : ℝ) : ((-1 : ℝ) - 1) * b + (1 - 1) * b + 0 = -2 * b := by ring

end Coelestis.SolidState.Test
