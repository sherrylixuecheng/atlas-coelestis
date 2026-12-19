import Coelestis.ParticlePhysics.U1AnomalyMatching

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

-- Distinct chiral lists realize the same nonzero cubic coefficient.
example : u1CubicAnomaly [-6, 1, 5] = -90 ∧ u1CubicAnomaly [-5, 2, 3] = -90 := by
  decide

-- A single spectator list cancels the nonzero coefficient in both descriptions.
example : u1CubicAnomaly ([-6, 1, 5] ++ [6, -1, -5]) = 0 ∧
    u1CubicAnomaly ([-5, 2, 3] ++ [6, -1, -5]) = 0 := by
  decide

example : ¬ ([-5, 2, 3] : List ℤ).Perm ([4] ++ [-4] ++ [0]) := by
  exact u1_cubic_anomaly_rules_out_vectorlike_ir [-6, 1, 5] [-5, 2, 3]
    [6, -1, -5] [4] 1 (by decide) (by decide) (by decide)

-- A vectorlike candidate cannot share the spectators of the anomalous UV list.
example : ¬ ∃ spectators : List ℤ,
    u1CubicAnomaly ([-6, 1, 5] ++ spectators) = 0 ∧
    u1CubicAnomaly ([4, 0, -4] ++ spectators) = 0 := by
  intro h
  have hMatch := (u1_cubic_anomaly_matching_iff_common_spectators
    [-6, 1, 5] [4, 0, -4]).mpr h
  exact (by decide : u1CubicAnomaly [-6, 1, 5] ≠ u1CubicAnomaly [4, 0, -4]) hMatch

end CoelestisTest.ParticlePhysics
