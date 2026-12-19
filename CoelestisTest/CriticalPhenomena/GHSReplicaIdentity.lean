import Coelestis.CriticalPhenomena.GHSReplicaIdentity

set_option autoImplicit false

open Coelestis.CriticalPhenomena

example : (let w : Fin 2 → ℝ := ![1, 2]; let x : Fin 2 → ℝ := ![0, 1]
    (∑ q : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      (x q.1 + x q.2.1 - x q.2.2.1 - x q.2.2.2) *
      (x q.1 - x q.2.1 + x q.2.2.1 - x q.2.2.2) *
      (-x q.1 + x q.2.1 + x q.2.2.1 - x q.2.2.2) *
      (w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2))) = 24 := by
  have h := ghs_four_replica_identity (![1, 2] : Fin 2 → ℝ)
    ![0, 1] ![0, 1] ![0, 1] (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at h
  exact h
