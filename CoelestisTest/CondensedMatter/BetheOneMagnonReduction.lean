import Coelestis.CondensedMatter.BetheOneMagnonReduction

open Coelestis.CondensedMatter

example : xxxSingleFlip (0 : Fin 3) ∘ Equiv.swap 0 1 = xxxSingleFlip 1 := by
  rw [xxx_single_flip_exchange, Equiv.swap_apply_left]
