import Coelestis.SoftMatter.HelfrichRoundSphereGaussBonnet

/-! # Regular chart at the equator and Gaussian term of a radius-two sphere. -/
set_option autoImplicit false
namespace Coelestis.SoftMatter

example : helfrichRoundGaussian 2 ![Real.pi / 2, 0] = 1 / 4 := by
  rw [helfrich_round_gaussian 2 (by norm_num)]
  · norm_num
  · simp

example : (∫ θ in (0 : ℝ)..Real.pi, 2 * Real.pi *
    (helfrichRoundGaussian 2 ![θ, 0] * (2 ^ 2 * Real.sin θ))) =
    4 * Real.pi := helfrich_round_curvature_integral 2 (by norm_num)

end Coelestis.SoftMatter
