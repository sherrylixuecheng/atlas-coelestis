import Coelestis.CriticalPhenomena.IsingCurrentFixedUnion

open Set Coelestis.CriticalPhenomena

example :
    isingCurrentParity (fun _ : Unit => (univ : Set Unit)) (univ \ ∅) () = 1 := by
  rw [ising_current_complement_parity _ _ _ (empty_subset _) ()]
  simp [isingCurrentParity]
