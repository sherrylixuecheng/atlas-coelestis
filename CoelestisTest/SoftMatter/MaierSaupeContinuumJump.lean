import Coelestis.SoftMatter.MaierSaupeContinuumJump
namespace Coelestis.SoftMatter
example :
    (∫ u in (-1 : ℝ)..1, Real.exp (0 * ((3 * u ^ 2 - 1) / 2)) / 2) = 1 := by
  simp [intervalIntegral.integral_const]
  norm_num
end Coelestis.SoftMatter
