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


open Coelestis.AMOPhysics

-- Three-point counting measure, g = 5, sign-changing profiles (3, -2, 0) and (-3, 2, 0):
-- zero gap budget forces equal densities although the amplitudes differ.
example : (fun i : Fin 3 => (![3, -2, 0] : Fin 3 → ℝ) i ^ 2) =ᵐ[Measure.count]
    (fun i => (![-3, 2, 0] : Fin 3 → ℝ) i ^ 2) := by
  apply gp_integrated_minimizer_density _ _ _ (fun _ => 0) 5 (by norm_num)
  · exact integrable_zero _ _ _
  · exact Integrable.of_finite
  · refine Filter.Eventually.of_forall fun i => ?_
    fin_cases i <;> norm_num
  · simp
