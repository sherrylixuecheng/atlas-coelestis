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

namespace GHSTest
open Coelestis.CriticalPhenomena

-- Two sites, antiferro-free couplings J₀₁ = J₁₀ = 3, fields (2, -1), spins (+, -):
-- log weight 3·(-1) + 3·(-1) + 2·1 + (-1)·(-1) = -3.
example : ghsLogWeight (fun i j : Fin 2 => if i = j then 0 else 3) ![2, -1] ![true, false] = -3 := by
  simp [ghsLogWeight, ghsField, ghsSpin, Fin.sum_univ_two]
  norm_num

-- Nonzero ferromagnetic couplings, field and source on two sites preserve the moment cone.
example : ghsPreserves (fun q : Fin 2 → GHSCell => Real.exp (ghsFour
    (fun s => ghsLogWeight (fun _ _ : Fin 2 => 1) (fun _ => 1 / 2) s + 2 * ghsField (fun _ => 1) s) q)) :=
  ghs_weight_multiplier _ _ _ 2 (fun _ _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num)

end GHSTest
