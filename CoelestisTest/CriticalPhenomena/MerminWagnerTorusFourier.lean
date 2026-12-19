import Coelestis.CriticalPhenomena.MerminWagnerTorusFourier

set_option autoImplicit false
open Coelestis.CriticalPhenomena

example : ‖mwTorusCharacter (L := 4) (1, 1) (2, 3)‖ = 1 :=
  mw_torus_character_norm _ _

example (x : ZMod 4 × ZMod 4) :
    ‖mwTorusCharacter (2, 0) x - mwTorusCharacter (2, 0) (x + (1, 0))‖ ^ 2 = 4 := by
  have h := (mw_torus_nearest_weights (L := 4) 2 0 x).1
  norm_num [show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.cos_pi] at h
  exact h
