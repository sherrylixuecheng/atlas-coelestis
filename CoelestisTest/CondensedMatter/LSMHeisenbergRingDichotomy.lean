import Coelestis.CondensedMatter.LSMHeisenbergRingDichotomy

open Coelestis.CondensedMatter
open scoped BigOperators

example :
    ∃ ψ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      ∀ χ : LSMSiteConfig 1 → ℂ, lsmHeisenbergRingEnergy 1 ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy 1 χ :=
  lsm_heisenberg_ring_ground_exists 1
