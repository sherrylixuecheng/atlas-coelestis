import Coelestis.CondensedMatter.DeltaCombBandGap

open Coelestis.CondensedMatter

open Filter Topology

example : deltaCombDiscriminant 1 Real.pi = -1 :=
  (delta_comb_first_gap_edge (P := 1) (by norm_num)).1

example : ∀ᶠ x in 𝓝[>] Real.pi, 1 < |deltaCombDiscriminant 1 x| :=
  (delta_comb_first_gap_edge (P := 1) (by norm_num)).2.2
