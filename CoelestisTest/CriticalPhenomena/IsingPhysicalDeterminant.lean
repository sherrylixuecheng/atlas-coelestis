import Coelestis.CriticalPhenomena.IsingPhysicalDeterminant

open Coelestis.CriticalPhenomena

example : 0 < (isingPhysicalSection (3/4) {0,1,2}).det.re :=
  ising_physical_det_positive (by norm_num) _

example : (isingPhysicalSection 0 {-2,0,3}).det.re = 1 := by
  rw [ising_physical_section_zero, Matrix.det_one, Complex.one_re]
