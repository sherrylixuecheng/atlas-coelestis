import Coelestis.ParticlePhysics.CKMMassBases

open Coelestis.ParticlePhysics

open Matrix

example : ckmFromMassBases (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 =
    -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [ckmFromMassBases]

example : ckmFromMassBases (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 ∈
    Matrix.unitaryGroup (Fin 2) ℂ := by
  apply ckm_from_mass_bases_unitary
  · apply Matrix.mem_unitaryGroup_iff.mpr
    simp
  · simp
