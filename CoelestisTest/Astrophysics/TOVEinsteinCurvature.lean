import Coelestis.Astrophysics.TOVEinsteinCurvature

/-! # Flat spherical areal chart and its zero mass aspect. -/
set_option autoImplicit false
namespace Coelestis.Astrophysics

open GravityInLean

example (r : ℝ) : tovMetricMass (fun _ => 1) r = 0 := by simp [tovMetricMass]

example : Regular (fun _ => 1) (fun _ => 1)
    (![0, 1, Real.pi / 2, 0] : Coords 4) := by
  constructor
  · norm_num
  · simp
  · norm_num
  · norm_num
  · exact differentiableAt_const 1
  · simpa using
      (differentiableAt_const (0 : ℝ) : DifferentiableAt ℝ (fun _ : ℝ => 0) 1)
  · exact differentiableAt_const 1

end Coelestis.Astrophysics
