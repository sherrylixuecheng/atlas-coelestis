import Coelestis.QuantumInformation.QutritExtendedStabilizer

/-!
The special phases `1` and `-1` fail the separation condition; `i` satisfies it.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation

example : ((-1 : ℂ)) ^ 6 = 1 := by norm_num

/-- The phase `i` is on the generic branch. -/
example : (Complex.I) ^ 6 ≠ 1 := by
  have h : Complex.I ^ 6 = -1 := by
    linear_combination (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  rw [h]
  norm_num

/-- The trivial level phase satisfies the cube hypothesis. -/
example : qutritLevelPhase 1 * qutritShift * qutritLevelPhase (1 ^ 2) =
    (1 : ℂ) ^ 2 • (qutritShift * Matrix.diagonal ![1, 1, 1 ^ 2]) :=
  qutritLevelPhase_conj_shift (one_pow 3)

end Coelestis.QuantumInformation.Test
