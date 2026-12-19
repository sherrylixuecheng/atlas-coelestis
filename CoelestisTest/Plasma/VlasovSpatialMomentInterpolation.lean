import Coelestis.Plasma.VlasovSpatialMomentInterpolation

/-! PL-15 known answer for a single spatial point, with density 2 and moment 4. -/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

example :
    (∫ _ : ℝ, (2 : ℝ) ^ (2 : ℝ) ∂Measure.dirac (0 : ℝ)) ≤
      (1 : ℝ) * ∫ _ : ℝ, (4 : ℝ) ∂Measure.dirac (0 : ℝ) := by
  norm_num [Real.rpow_two]

example : Integrable (fun _ : ℝ => (4 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  exact integrable_const _

end Coelestis.Plasma
