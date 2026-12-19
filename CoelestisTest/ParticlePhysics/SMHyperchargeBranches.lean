import Coelestis.ParticlePhysics.SMHyperchargeBranches

open Coelestis.ParticlePhysics

example : (-3 : ℚ) = -3 * 1 ∧ (6 : ℚ) = 6 * 1 ∧
    (((1 : ℚ) = 0 ∧ (2 : ℚ) = -(-4)) ∨
      ((-4 : ℚ) = -4 * 1 ∧ (2 : ℚ) = 2 * 1) ∨
      ((-4 : ℚ) = 2 * 1 ∧ (2 : ℚ) = -4 * 1)) :=
  sm_hypercharge_local_anomaly_branches 1 (-4) 2 (-3) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
