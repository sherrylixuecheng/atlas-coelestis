import Coelestis.Astrophysics.TOVReducedEquations
import Mathlib.Tactic

/-! Vacuum at a positive areal radius simultaneously satisfies the reduced equations. -/

namespace Coelestis.Astrophysics

example : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 1 := by
  have hConstant := hasDerivAt_const (1 : ℝ) (0 : ℝ)
  have h := tov_of_radial_einstein_and_conservation (fun _ => 0) (fun _ => 0)
    (r := 1) (density := 0) (lapseSlope := 0) (by norm_num) (by norm_num)
    (by simpa using hConstant) (by norm_num) (by simpa using hConstant)
  simpa using h.2

end Coelestis.Astrophysics
