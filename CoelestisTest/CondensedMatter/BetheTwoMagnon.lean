import Coelestis.CondensedMatter.BetheTwoMagnon

/-! # Two-magnon coordinate scattering tests (toward CD-04) -/

set_option autoImplicit false

open Coelestis.CondensedMatter

example : xxxTwoMagnonWave (-1) 1 1 1 0 2 = 2 := by
  norm_num [xxxTwoMagnonWave]

example : xxxTwoMagnonWave (-1) 1 1 1 0 2 = xxxTwoMagnonWave (-1) 1 1 1 2 4 :=
  xxxTwoMagnon_periodic_winding 4 (-1) 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 2
