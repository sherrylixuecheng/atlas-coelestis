import Coelestis.ParticlePhysics.PartonCliffordTrace

open Coelestis.ParticlePhysics

example : Matrix.trace ((1 : Matrix (Fin 4) (Fin 4) ℂ) * 1 * 1 * 1) = 4 := by
  simpa using
    (parton_clifford_trace_four 1 1 1 1 1 1 1 1 1 1
      (by simp [two_smul]) (by simp [two_smul]) (by simp [two_smul])
      (by simp [two_smul]) (by simp [two_smul]) (by simp [two_smul]))
