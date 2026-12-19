import Coelestis.ParticlePhysics.FroissartLegendreRecurrence

/-! PP-23 · The nonconstant quadratic Legendre moment on the ellipse axis. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

example (a : ℝ) : ellipticLegendreKernel a 2 = (3 * Real.cosh a ^ 2 - 1) / 2 := by
  have h := ellipticLegendreKernel_recurrence a 0
  rw [(ellipticLegendreKernel_initial a).1, (ellipticLegendreKernel_initial a).2] at h
  norm_num at h
  nlinarith

end Coelestis.ParticlePhysics
