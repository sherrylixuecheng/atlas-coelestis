import Coelestis.CriticalPhenomena.GHSInteraction

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

example (i j : V) :
    0 ≤ ∑ q : V → GHSCell, ghsFour (fun s => ghsSpin (s i) * ghsSpin (s j)) q :=
  ghs_sum_nonneg (ghs_bond_multiplier i j)

example : ghsLogWeight (fun _ _ : Unit => 0) (fun _ => 2) (fun _ => false) = -2 := by
  norm_num [ghsLogWeight, ghsField, ghsSpin]

end Coelestis.CriticalPhenomena
