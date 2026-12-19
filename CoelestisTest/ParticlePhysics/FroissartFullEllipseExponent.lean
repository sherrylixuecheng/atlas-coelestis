import Coelestis.ParticlePhysics.FroissartFullEllipseExponent

/-! PP-23 · The zero wave has unit kernel and nonnegative unit amplitude. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

private theorem zeroKernel : ellipticLegendreKernel 0 0 = 1 := by
  simp [ellipticLegendreKernel, Real.pi_pos.ne']

example : 1 / (2 * Real.pi) ≤ ellipticLegendreKernel 0 0 := by
  simpa using elliptic_legendre_full_exponent 0 le_rfl 0

example : (1 : ℝ) ≤ 2 * Real.pi := by
  have h := froissart_ellipse_full_exponent 0 1 le_rfl ({0} : Finset ℕ) (fun _ => 1)
    (fun _ _ => by norm_num) (by simp [zeroKernel]) 0 (by simp)
  simpa using h

end Coelestis.ParticlePhysics
