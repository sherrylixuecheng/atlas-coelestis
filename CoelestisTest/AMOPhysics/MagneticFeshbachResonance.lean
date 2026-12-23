import Coelestis.AMOPhysics.MagneticFeshbachResonance

/-!
# AM-24 · Threshold equations and known values

Take background length 2, differential moment 1, bare crossing 5, shift 1 and coupling 2.
The dressed crossing is 4 and the signed width is 2. At the bare crossing the equations
have the finite solution `z = -2`, `a = -2`. At field 6 the length is zero, and at field 4
there is no finite solution. The scattering length has a simple pole at 4 with residue
`-g ^ 2 / μ = -4`.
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

open Filter Topology in
/-- Non-vacuity of the residue theorem: `B0 = 5 - 1/1`, width `2 ^ 2 / (2 * 1)`, residue `-4`. -/
example :
    Tendsto (fun B : ℝ => (B - (5 - 1 / 1)) * (2 * (1 - 2 ^ 2 / (2 * 1) / (B - (5 - 1 / 1)))))
        (𝓝[≠] (5 - 1 / 1)) (𝓝 (-(2 ^ 2 / 1))) ∧ -((2 : ℝ) ^ 2 / 1) ≠ 0 :=
  magneticFeshbach_residue 2 1 5 1 2 (by norm_num) (by norm_num) (by norm_num)

end Coelestis.AMOPhysics
