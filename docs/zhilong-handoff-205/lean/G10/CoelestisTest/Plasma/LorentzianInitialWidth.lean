import Coelestis.Plasma.LorentzianInitialWidth

/-!
# Tests for the mismatched-width density (PL-61)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Plasma.Test

/-- Known answer: the density starts at one. -/
example : mismatchedWidthDensity 0 = 1 := by
  norm_num [mismatchedWidthDensity]

/-- Known answer at `t = π`: the oscillating bracket equals minus one. -/
example : mismatchedWidthDensity Real.pi =
    Real.exp (-Real.pi) / 2 - Real.exp (-2 * Real.pi) / 2 := by
  rw [mismatchedWidthDensity, Real.cos_pi, Real.sin_pi]
  ring

end Coelestis.Plasma.Test
