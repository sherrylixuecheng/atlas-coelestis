import Coelestis.SoftMatter.HelfrichConformalTorus

/-! PS-20 tests for a constant conformal metric and nonzero local curvature. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

example : helfrichConformalGaussian 0 0 0 1 2 = -3 := by
  norm_num [helfrichConformalGaussian]

example :
    (∫ _z : ℝ × ℝ, (1 : ℝ) * (helfrichConformalGaussian 0 0 0 0 0 *
      Real.exp (2 * 0)) ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Ioc (0 : ℝ) 1)))) = 0 := by
  exact helfrich_periodic_conformal_gaussian_energy
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    0 1 0 1 1 zero_le_one zero_le_one continuous_const continuous_const
    (fun x _ => hasDerivAt_const x (0 : ℝ))
    (fun _ y => hasDerivAt_const y (0 : ℝ)) (fun _ => rfl) (fun _ => rfl)

end Coelestis.SoftMatter
