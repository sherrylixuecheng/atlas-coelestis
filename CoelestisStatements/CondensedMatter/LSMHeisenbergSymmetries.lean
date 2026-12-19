import CoelestisStatements.CondensedMatter.LSMHeisenbergTrial

/-!
# CD-09 · Translation and global spin-flip symmetry of the ring form

Cyclic translation reindexes sites and configurations. Global spin
flip reverses the orientation used to count a hopping pair, leaving
the real hopping contribution unchanged. Both symmetries preserve
the energy form, and spin flip replaces the down-spin number q by
N−q. These facts apply to the same ring form as the trial theorem.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

def lsmSpinFlip {n : ℕ} : LSMSiteConfig n ≃ LSMSiteConfig n :=
  Equiv.piCongrRight fun _ => Equiv.boolNot

theorem lsm_siteNext_eq_rotate {n : ℕ} (i : Fin (n + 1)) :
    lsmSiteNext i = finRotate (n + 1) i := by
  sorry

theorem lsm_shift_apply {n : ℕ} (σ : LSMSiteConfig n) (i : Fin (n + 1)) :
    lsmShift σ i = σ (finRotate (n + 1) i) := by
  sorry

theorem lsm_spinFlip_occupation {n : ℕ} (σ : LSMSiteConfig n) :
    lsmOccupation (lsmSpinFlip σ) + lsmOccupation σ = n + 1 := by
  sorry

theorem lsm_bondSwap_occupation {n : ℕ} (i : Fin (n + 1)) (σ : LSMSiteConfig n) :
    lsmOccupation (lsmBondSwap i σ) = lsmOccupation σ := by
  sorry

theorem lsm_hopping_as_indicator {n : ℕ} (ψ : LSMSiteConfig n → ℂ) (i : Fin (n + 1)) :
    (lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i)).re =
      ∑ σ : LSMSiteConfig n, if σ i = true ∧ σ (lsmSiteNext i) = false
      then (star (ψ σ) * ψ (lsmBondSwap i σ)).re else 0 := by
  sorry

theorem lsm_heisenberg_spinFlip_energy {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    lsmHeisenbergRingEnergy J (fun σ => ψ (lsmSpinFlip σ)) = lsmHeisenbergRingEnergy J ψ := by
  sorry

theorem lsm_heisenberg_shift_energy {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    lsmHeisenbergRingEnergy J (fun σ => ψ (lsmShift σ)) = lsmHeisenbergRingEnergy J ψ := by
  sorry

end Coelestis.CondensedMatter
