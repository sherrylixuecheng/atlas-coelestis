import Coelestis.Foundations.StoichiometricMassConservation

set_option autoImplicit false

namespace Coelestis.Foundations

open BioCore

private def water : Species := ⟨"H2O", [(1, 2), (8, 1)]⟩

example : (net [(4, water)] 1 : ℝ) = 8 := by
  norm_num [net, water, amount]

example :
    (fun q : Qty => if q = 1 then (1 : ℝ) else 16) 1 * (net [(4, water)] 1 : ℝ) /
      (∑ q ∈ ({1, 8} : Finset Qty),
        (fun q : Qty => if q = 1 then (1 : ℝ) else 16) q * (net [(4, water)] q : ℝ)) = 1 / 9 := by
  norm_num [net, water, amount, Finset.sum_insert]

end Coelestis.Foundations
