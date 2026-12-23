import Coelestis.CondensedMatter.OneHoleSaturatedSpinSector

open Coelestis.CondensedMatter
open scoped BigOperators

private def down : oneHoleSpinConfig (false : Bool) := fun _ => true

example : Nonempty (OneHoleDownSector (ι := Bool) 1) :=
  ⟨⟨false, ⟨down, by decide⟩⟩⟩

example : oneHoleDownCount (true : Bool) (oneHoleSpinHop false true down) = 1 :=
  (oneHole_hop_down_count false true down).trans (by decide)

open Coelestis.CondensedMatter Matrix
open scoped Matrix

-- One hole on four sites: hole at 0, down spins on sites 1 and 3; hopping to 2 keeps two downs.
private def twoDown : oneHoleSpinConfig (0 : Fin 4) := fun k => decide (k.val.val % 2 = 1)

example : oneHoleDownCount (0 : Fin 4) twoDown = 2 := by decide

example : oneHoleDownCount (2 : Fin 4) (oneHoleSpinHop 0 2 twoDown) = 2 :=
  (oneHole_hop_down_count 0 2 twoDown).trans (by decide)

example : Nonempty (OneHoleDownSector (ι := Fin 4) 2) := ⟨⟨0, ⟨twoDown, by decide⟩⟩⟩
