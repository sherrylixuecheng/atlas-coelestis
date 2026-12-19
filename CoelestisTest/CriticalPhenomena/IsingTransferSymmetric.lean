import Coelestis.CriticalPhenomena.IsingTransferSymmetric

open Coelestis.CriticalPhenomena

example (a b : Fin 3 → Bool) : isingTransferSymmetric 2 0 a b = 1 := by
  simp [isingTransferSymmetric, isingTransferDiagonal]
