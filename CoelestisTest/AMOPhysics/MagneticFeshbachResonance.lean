import Coelestis.AMOPhysics.MagneticFeshbachResonance

/-!
# AM-25 · Threshold equations and known values

Take background length 2, differential moment 1, bare crossing 5, shift 1 and coupling 2.
The dressed crossing is 4 and the signed width is 2. At the bare crossing the equations
have the finite solution `z = -2`, `a = -2`. At field 6 the length is zero, and at field 4
there is no finite solution.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

example : feshbachThresholdEquations 2 1 5 1 2 5 (-2) (-2) := by
  norm_num [feshbachThresholdEquations]

example (a z : ℝ) (h : feshbachThresholdEquations 2 1 5 1 2 6 z a) : a = 0 := by
  have hLength := (magneticFeshbach_scatteringLength_iff 2 1 5 1 2 6 z a
    (by norm_num) (by norm_num) (by norm_num)).mp h |>.2
  norm_num at hLength
  exact hLength

example (a z : ℝ) : ¬ feshbachThresholdEquations 2 1 5 1 2 4 z a := by
  have h := magneticFeshbach_noSolution_atResonance 2 1 5 1 2 z a (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Coelestis.AMOPhysics
