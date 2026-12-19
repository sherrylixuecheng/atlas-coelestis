import Coelestis.ParticlePhysics.ElectroweakNeutralMass

open Coelestis.ParticlePhysics

open Matrix

example : electroweakNeutralMassSq 2 1 1 *ᵥ ![1, 1] = 0 :=
  (electroweak_neutral_modes 2 1 1).1

example : electroweakNeutralMassSq 2 1 1 *ᵥ ![1, -1] =
    (2 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
  have h := (electroweak_neutral_modes 2 1 1).2
  norm_num at h ⊢
  exact h
