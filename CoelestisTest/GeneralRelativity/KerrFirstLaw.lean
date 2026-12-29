import Coelestis.GeneralRelativity.KerrFirstLaw

/-!
# Tests for the first law of Kerr black-hole mechanics (GR-59)

* Non-vacuity: the path `M(s) = 1 + s`, `a(s) = 3/5` satisfies every hypothesis at `t = 0`
  (`a² = 9/25 < 1 = M²`).
* Known answer: Schwarzschild `M = 1`, `a = 0` has entropy `S = A/4 = 4π`.
-/

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-- Non-vacuity witness: a mass-increasing path at fixed `a = 3/5` satisfies all hypotheses. -/
example : (1 : ℝ) = kerrTemperature 1 (3 / 5)
      * deriv (fun s => kerrEntropy (1 + s) (3 / 5)) 0
    + kerrAngularVelocity 1 (3 / 5) * deriv (fun s => kerrAngularMomentum (1 + s) (3 / 5)) 0 := by
  have h := kerr_first_law (m := fun s : ℝ => 1 + s) (α := fun _ => (3 / 5 : ℝ)) (t := 0)
    (m' := 1) (α' := 0) (by norm_num) (by norm_num)
    ((hasDerivAt_id' (0 : ℝ)).const_add 1) (hasDerivAt_const _ _)
  simpa using h.2.2

/-- Known answer: the Schwarzschild entropy at `M = 1` is `S = A/4 = 4π`. -/
example : kerrEntropy 1 0 = 4 * Real.pi := by
  rw [kerrEntropy, kerrArea, kerrRPlus]
  norm_num <;> ring

end Coelestis.GeneralRelativity.Test
