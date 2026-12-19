import Coelestis.CriticalPhenomena.IsingPhysicalBulkMass

open Coelestis.CriticalPhenomena Finset

example (b : ℤ → ℝ) :
    (∑' m : ℤ, ((1 - m.natAbs : ℕ) : ℝ) * b m) = b 0 := by
  rw [← ising_lag_sum]
  have hIco : Ico (0 : ℤ) 1 = {0} := by
    ext i
    simp
    omega
  simpa [hIco]

example : (∑' m : ℤ, ((3 - m.natAbs : ℕ) : ℝ) * (1 : ℝ)) = 9 := by
  rw [← ising_lag_sum]
  norm_num [Int.card_Ico]
