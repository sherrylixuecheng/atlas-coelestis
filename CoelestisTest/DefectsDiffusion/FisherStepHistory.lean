import Coelestis.DefectsDiffusion.FisherStepHistory

/-! # A single jump of amplitude two at time one, observed at time three. -/
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion

example : fisherStepBulk ({()} : Finset Unit) 1 (fun _ => 1) (fun _ => 2) 3 0 = 2 := by
  simpa using (fisher_step_wall_flux ({()} : Finset Unit) 1 3 (fun _ => 1) (fun _ => 2)
    (by norm_num) (by intro i hi; norm_num)).1

example : -1 * deriv (fisherStepBulk ({()} : Finset Unit) 1 (fun _ => 1) (fun _ => 2) 3) 0 =
    2 / (Real.sqrt Real.pi * Real.sqrt 2) := by
  simpa [show (3 : ℝ) - 1 = 2 by norm_num] using
    (fisher_step_wall_flux ({()} : Finset Unit) 1 3 (fun _ => 1) (fun _ => 2)
    (by norm_num) (by intro i hi; norm_num)).2

end Coelestis.DefectsDiffusion
