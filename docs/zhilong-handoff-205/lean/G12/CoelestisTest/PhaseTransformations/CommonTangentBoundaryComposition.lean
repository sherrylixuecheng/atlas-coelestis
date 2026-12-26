import Coelestis.PhaseTransformations.CommonTangentBoundaryComposition

/-!
# Tests for PT-02 · Boundary composition

1. Known answer: the equilibrium Gibbs energy vanishes at `x = 1/4`.
2. The one-sided slope inequality is strict for the example: `0 ≤ 1`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations.Test

open Set OMAI.PhyslibBridge.Calphad in
/-- Test 1: the value on the chord. -/
example : equilibriumGibbs boundaryTangentPair (1 / 4) = 0 := by
  rw [boundaryTangentPair_coexist (1 / 4) ⟨by norm_num, by norm_num⟩]
  change ((1 / 2 - 1 / 4) * (0 : ℝ) + (1 / 4 - 0) * (1 / 2 - 1 / 2) ^ 2) / (1 / 2 - 0) = 0
  norm_num

/-- Test 2: the one-sided condition holds with slope `0` and right derivative `1`. -/
example : (0 : ℝ) ≤ 1 :=
  slope_le_rightDeriv_of_line_le (g := fun y => y) (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt
    (fun y hy => by linarith [hy.1])

end Coelestis.PhaseTransformations.Test
