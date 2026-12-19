import Coelestis.CriticalPhenomena.IsingPhysicalSection

open Coelestis.CriticalPhenomena

example : (isingPhysicalSection 0 {-1,0,2}).det = 1 := by
  rw [ising_physical_section_zero, Matrix.det_one]

example : (isingPhysicalSection (1/2) {0,1,2}).det ≠ 0 :=
  ising_physical_det_ne_zero (by norm_num) _

example : (isingPhysicalSection (-1/3) {-2,3}).det.im = 0 :=
  ising_physical_det_real (by norm_num) _
