import Coelestis.Environmental.GaussianPlume

set_option autoImplicit false

/-!
# Tests for the Gaussian plume

Non-vacuity: `Q = u = K_y = K_z = 1`, source height `H = 1`, downwind distance `x = 1` satisfy
every hypothesis of the three theorems; they are instantiated below.

Known answers (independent of the theorems):
* a Gaussian factor equals 1 on its centre line, `gaussFactor u K b x b = 1`;
* for a ground-level source (`H = 0`) with `Q = u = K_y = K_z = 1`, the ground concentration on
  the axis at `x = 1` is `c(1, 0, 0) = 1/(4π) · 1 · (1 + 1) = 1/(2π)` (source and image add).
-/

namespace Coelestis.Environmental.Test.GaussianPlume

open Real Set MeasureTheory Coelestis.Environmental

/-- Known answer: a Gaussian factor is 1 at its centre. -/
example (u K b x : ℝ) : gaussFactor u K b x b = 1 := by
  simp [gaussFactor]

/-- Known answer: ground-level source, axis concentration `c(1, 0, 0) = 1/(2π)`. -/
example : plumeConcentration 1 1 1 1 0 1 0 0 = 1 / (2 * π) := by
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  simp only [plumeConcentration, plumePrefactor, verticalFactor, gaussFactor]
  norm_num <;> field_simp <;> ring

/-- Non-vacuity of the PDE hypotheses (`K_y = K_z = 1`, `x = 1`). -/
example (y z : ℝ) :
    1 * deriv (fun x' => plumeConcentration 1 1 1 1 1 x' y z) 1 =
      1 * deriv (fun y' => deriv (fun y'' => plumeConcentration 1 1 1 1 1 1 y'' z) y') y +
        1 * deriv (fun z' => deriv (fun z'' => plumeConcentration 1 1 1 1 1 1 y z'') z') z :=
  plume_advectionDiffusion 1 1 1 1 1 one_pos one_pos one_pos y z

/-- Reflection at the ground for the witness plume. -/
example (y : ℝ) : deriv (fun z => plumeConcentration 1 1 1 1 1 1 y z) 0 = 0 :=
  plume_groundReflection 1 1 1 1 1 1 y

/-- Non-vacuity of the mass-flux hypotheses: the witness plume carries flux `Q = 1`. -/
example : ∫ y, ∫ z in Ioi 0, 1 * plumeConcentration 1 1 1 1 1 1 y z = 1 :=
  plume_massFlux 1 1 1 1 1 one_pos one_pos one_pos one_pos

end Coelestis.Environmental.Test.GaussianPlume
