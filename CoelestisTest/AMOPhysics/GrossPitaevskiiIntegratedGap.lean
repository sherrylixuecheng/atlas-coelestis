import Coelestis.AMOPhysics.GrossPitaevskiiIntegratedGap

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.AMOPhysics

example : (fun _ : ℝ => (1 : ℝ)^2) =ᵐ[(Measure.dirac 0)] (fun _ : ℝ => (-1 : ℝ)^2) := by
  apply gp_integrated_minimizer_density _ _ _ (fun _ => 0) 1 (by norm_num)
  · simp
  · norm_num
  · norm_num
  · simp

end Coelestis.AMOPhysics
