import Coelestis.DefectsDiffusion.IsotopeKineticFractionBracket

/-!
# Tests for DD-15 · Bracket of the secant kinetic factor

1. Nonvacuity and known answer: `M = 1`, masses `1` and `4` have fractions `1/2` and `4/5`.
2. Large host mass: `M = 99`, masses `1` and `4` give an upper bound below `1/25`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion.Test

/-- Test 1: the catalogue masses. -/
example : (1 / 2 : ℝ) < secantKineticFactor 1 1 4 ∧ secantKineticFactor 1 1 4 < 4 / 5 := by
  have h := secantKineticFactor_mem_Ioo (M := 1) (mα := 1) (mβ := 4) one_pos one_pos (by norm_num)
  norm_num at h
  exact h

/-- Test 2: a heavy host leaves little kinetic energy in the tracer. -/
example : secantKineticFactor 99 1 4 < 1 / 25 := by
  have h := (secantKineticFactor_mem_Ioo (M := 99) (mα := 1) (mβ := 4) (by norm_num) one_pos
    (by norm_num)).2
  norm_num at h
  linarith

end Coelestis.DefectsDiffusion.Test
