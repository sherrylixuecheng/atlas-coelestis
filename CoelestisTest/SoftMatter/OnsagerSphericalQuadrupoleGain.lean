import Coelestis.SoftMatter.OnsagerSphericalQuadrupoleGain

/-! # Azimuth average and kernel at a director-aligned rod. -/
set_option autoImplicit false
namespace Coelestis.SoftMatter

example (θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
      (Real.cos θ + (0 : ℝ) * Real.cos φ)) / (2 * Real.pi) =
        onsagerTrialQuadrupole (Real.cos θ) := by
  have hunit : onsagerTrialQuadrupole 1 = 1 := by norm_num [onsagerTrialQuadrupole]
  simpa only [one_mul, zero_mul, add_zero, hunit] using
    onsager_quadrupole_azimuth_average 1 0 θ (by norm_num)

example : onsagerTrialQuadrupole 1 = 1 := by norm_num [onsagerTrialQuadrupole]

end Coelestis.SoftMatter
