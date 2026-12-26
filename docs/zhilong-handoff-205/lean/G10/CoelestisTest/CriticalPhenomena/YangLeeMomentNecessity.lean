import Coelestis.CriticalPhenomena.YangLeeMomentNecessity

/-!
# Tests for the alternating Yang-Lee roots (CP-37)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

/-- Known values of the alternating root. -/
example : alternatingRoots 0 0 = 2 * Complex.I ∧ alternatingRoots 1 0 = -(2 * Complex.I) := by
  constructor <;> simp [alternatingRoots]

/-- The first moments at consecutive volumes differ, so the dropped hypothesis does fail. -/
example : yangLeeCoeff (alternatingRoots 0) 1 1 ≠ yangLeeCoeff (alternatingRoots 1) 1 1 := by
  simp [yangLeeCoeff, alternatingRoots, Complex.ext_iff]
  norm_num

end Coelestis.CriticalPhenomena.Test
