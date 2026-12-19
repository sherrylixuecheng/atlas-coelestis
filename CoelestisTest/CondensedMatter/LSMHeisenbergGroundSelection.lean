import Coelestis.CondensedMatter.LSMHeisenbergGroundSelection

open Coelestis.CondensedMatter
open scoped BigOperators

example (ψ : LSMSiteConfig 1 → ℂ) :
    (∑ k : Fin 3, lsmHeisenbergRingEnergy 1 (lsmOccupationProjection k ψ)) =
      lsmHeisenbergRingEnergy 1 ψ :=
  (lsm_heisenberg_sector_decomposition 1 ψ).2
