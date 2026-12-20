import Coelestis.SoftMatter.HelfrichRoundSphereGaussBonnet

/-!
# PS-20 · Round-sphere Gaussian Helfrich term

The round chart calculation gives the closed-sphere Gaussian contribution
with constant modulus. This is the explicit smooth model used by the parent
Gauss–Bonnet claim.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- Constant Gaussian modulus on a round sphere contributes `4 π κ`. -/
theorem helfrich_round_gaussian_energy (r κ : ℝ) (hr : r ≠ 0) :
    κ * (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ))) =
      4 * Real.pi * κ := by
  rw [helfrich_round_curvature_integral r hr]
  ring

end Coelestis.SoftMatter
