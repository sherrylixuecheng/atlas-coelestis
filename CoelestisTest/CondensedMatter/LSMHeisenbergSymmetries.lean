import Coelestis.CondensedMatter.LSMHeisenbergSymmetries

open Coelestis.CondensedMatter

example (ψ : LSMSiteConfig 1 → ℂ) :
    lsmHeisenbergRingEnergy 1 (fun σ => ψ (lsmSpinFlip (lsmShift σ))) =
      lsmHeisenbergRingEnergy 1 ψ := by
  rw [lsm_heisenberg_shift_energy 1 (fun σ => ψ (lsmSpinFlip σ)),
    lsm_heisenberg_spinFlip_energy]

example : lsmOccupation (lsmSpinFlip (fun _ : Fin 2 => false)) = 2 := by
  simpa [lsmOccupation] using lsm_spinFlip_occupation (fun _ : Fin 2 => false)
