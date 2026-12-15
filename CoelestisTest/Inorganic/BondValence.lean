import Coelestis.Inorganic.BondValence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-!
# IC-12 known answers

A two-bond periodic incidence quotient has one cation and one anion, with
two distinct bonds between their representatives. Each bond carries 1/2
valence unit in the exact model, giving charge magnitudes 1 on both sides.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

private def endIon (_ : Fin 2) : Unit := ()

private theorem halfValenceSum (a : Unit) :
    bondValenceSum endIon (fun _ => (1 / 2 : ℝ)) a = 1 := by
  cases a
  norm_num [bondValenceSum, endIon]

example (e : Fin 2) : paulingBondStrength endIon (fun _ => 1) e = 1 / 2 := by
  norm_num [paulingBondStrength, endIon]

example (r₀ b : ℝ) : exponentialBondValence r₀ b r₀ = 1 := by
  simp [exponentialBondValence]

example : ∀ a, bondValenceSum endIon (paulingBondStrength endIon (fun _ => 1)) a = 1 :=
  (bondValenceSums_pauling_iff endIon endIon (fun _ => 1 / 2)
    (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) (fun _ => rfl) halfValenceSum).mp
    halfValenceSum

end Coelestis.Inorganic
