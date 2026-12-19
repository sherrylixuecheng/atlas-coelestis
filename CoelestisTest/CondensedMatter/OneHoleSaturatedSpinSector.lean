import Coelestis.CondensedMatter.OneHoleSaturatedSpinSector

open Coelestis.CondensedMatter
open scoped BigOperators

private def down : oneHoleSpinConfig (false : Bool) := fun _ => true

example : Nonempty (OneHoleDownSector (ι := Bool) 1) :=
  ⟨⟨false, ⟨down, by decide⟩⟩⟩

example : oneHoleDownCount (true : Bool) (oneHoleSpinHop false true down) = 1 :=
  (oneHole_hop_down_count false true down).trans (by decide)
