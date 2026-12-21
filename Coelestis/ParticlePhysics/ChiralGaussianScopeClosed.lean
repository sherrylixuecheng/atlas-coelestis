import Coelestis.ParticlePhysics.ChiralGaussianCoefficient

/-! Scope-closed free Gaussian coefficient extracted from PP-10. -/
namespace Coelestis.ParticlePhysics

set_option autoImplicit false

theorem chiral_quadratic_gaussian_coefficient_scope_closed (t : ℝ) (ht : 0 < t)
    (f01 f02 f03 f12 f13 f23 : ℂ) :
    (↑((chiralFreeHeatDensity t * (t ^ 2 / 2) : ℝ)) : ℂ) *
        chiralSpinTrace (fieldStrengthClifford f01 f02 f03 f12 f13 f23 ^ 2) =
      -Complex.I * (f01 * f23 - f02 * f13 + f03 * f12) /
        (4 * (Real.pi : ℂ) ^ 2) := by
  exact chiral_quadratic_gaussian_coefficient t ht f01 f02 f03 f12 f13 f23

end Coelestis.ParticlePhysics
