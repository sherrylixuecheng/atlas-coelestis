import Coelestis.CriticalPhenomena.IsingPhysicalStrictBound

open Coelestis.CriticalPhenomena

example (S : Finset ℤ) (hS : S.Nonempty) :
    ‖(isingPhysicalSection (1/2) S).det‖ ^ 2 < 1 := by
  obtain ⟨δ, hd, hb⟩ := ising_physical_uniform_bound (k := 1/2) (by norm_num) (by norm_num)
  exact (hb S hS).2.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))

example (S : Finset ℤ) : (isingPhysicalSection 0 S).det = 1 := by
  rw [ising_physical_section_zero, Matrix.det_one]
