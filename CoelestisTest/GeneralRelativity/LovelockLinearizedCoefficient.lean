import Coelestis.GeneralRelativity.LovelockLinearizedCoefficient

set_option autoImplicit false

open Coelestis.GeneralRelativity

example : lovelockConformalDivergence 1 (-1 / 2) (fun _ _ _ => 1) 0 = 0 := by
  norm_num [lovelockConformalDivergence, Fin.sum_univ_four]
