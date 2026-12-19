import Coelestis.ParticlePhysics.TwoHiggsCP

open Coelestis.ParticlePhysics

open TwoHiggsDoublet

example : potential (0 : PotentialParameters) (⟨0, 0⟩ : TwoHiggsDoublet) =
    potential 0 (⟨0, 0⟩ : TwoHiggsDoublet) :=
  two_higgs_potential_cp_invariant 0 ⟨0, 0⟩ ⟨0, 0⟩
    (by simp) (by simp) (by simp) (by simp) rfl rfl (by simp)
