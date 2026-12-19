import Coelestis.CondensedMatter.LSMHeisenbergTrial

open Coelestis.CondensedMatter
open scoped BigOperators

example (ψ : LSMSiteConfig 1 → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hprob : ∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖)
    (hHalf : ∀ σ, ψ σ ≠ 0 → 2 * lsmOccupation σ = 2) :
    ∃ χ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
      (∑ σ, star (ψ σ) * χ σ) = 0 ∧
      lsmHeisenbergRingEnergy 1 χ - lsmHeisenbergRingEnergy 1 ψ ≤ Real.pi ^ 2 := by
  obtain ⟨χ, hm, _, ho, hc⟩ :=
    lsm_heisenberg_ring_trial (n := 1) (by decide) 1 (by norm_num) ψ hNorm hprob hHalf
  refine ⟨χ, hm, ho, hc.trans_eq ?_⟩
  norm_num
