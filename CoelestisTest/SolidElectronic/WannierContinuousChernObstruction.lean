import Coelestis.SolidElectronic.WannierContinuousChernObstruction

/-! # Constant unit section on a square cell. -/
set_option autoImplicit false
namespace Coelestis.SolidElectronic

open MeasureTheory Set

example : (∫ k in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), berryConnectionCurl
    (berrySectionConnection (fun _ : Unit => fun _ => 1) (1, 0))
    (berrySectionConnection (fun _ : Unit => fun _ => 1) (0, 1)) k) = 0 := by
  apply berry_periodic_section_curvature_zero
  · exact ⟨by norm_num, by norm_num⟩
  · intro i
    exact contDiff_const
  · intros
    rfl
  · intros
    rfl

end Coelestis.SolidElectronic
