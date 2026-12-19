import Coelestis.ParticlePhysics.FroissartEllipticKernel

open Coelestis.ParticlePhysics

example : ellipticLegendreKernel 0 9 = 1 := by
  simp [ellipticLegendreKernel, Real.pi_ne_zero, smul_eq_mul]
