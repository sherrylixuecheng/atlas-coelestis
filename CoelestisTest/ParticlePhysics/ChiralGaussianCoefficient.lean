import Coelestis.ParticlePhysics.ChiralGaussianCoefficient

open Coelestis.ParticlePhysics

example : chiralFreeHeatDensity 2 = 1 / (64 * Real.pi ^ 2) := by
  rw [chiral_free_heat_density 2 (by norm_num)]
  congr 1
  ring
