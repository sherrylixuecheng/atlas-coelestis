import Coelestis.QuantumFieldTheory.SchwingerProductLimit

open Coelestis.QuantumFieldTheory


/-- Two modes, each with occupation one half, give persistence one quarter. -/
example : spinorVacuumProduct ({0} : Finset ℕ) (fun _ => 2) (fun _ => 1 / 2) =
    1 / 4 := by
  norm_num [spinorVacuumProduct]
