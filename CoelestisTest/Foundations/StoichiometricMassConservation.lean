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

/-! Hydrogen combustion `2 H₂ + O₂ → 2 H₂O` as a one-reaction library. -/

private def hydrogen : Species := ⟨"H2", [(1, 2)]⟩

private def oxygen : Species := ⟨"O2", [(8, 2)]⟩

private def combustion : FSum := [(-2, hydrogen), (-1, oxygen), (2, water)]

private def mixture : FSum := [(2, hydrogen), (1, oxygen)]

/-- Hydrogen has mass `1`, every other element (here oxygen) mass `16`. -/
private noncomputable def massHO (q : Qty) : ℝ := if q = 1 then 1 else 16

private theorem combustion_balanced : Balanced combustion := by
  decide

private theorem combustion_library : ∀ r ∈ [combustion], Balanced r := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact combustion_balanced

private theorem combustion_feasible : Feasible mixture combustion := by
  unfold Feasible
  first
    | decide
    | simp [mixture, combustion, count, hydrogen, oxygen, water]

/-- Firing the combustion once reaches the product state from the stoichiometric mixture. -/
private theorem burn : Reach [combustion] mixture (mixture ++ combustion) :=
  Reach.step combustion (List.mem_singleton_self _) combustion_feasible (Reach.refl _)

/-- Known answer: the mixture `2 H₂ + O₂` carries mass `2·2·1 + 1·2·16 = 36`. -/
example : (∑ q ∈ ({1, 8} : Finset Qty), massHO q * (net mixture q : ℝ)) = 36 := by
  norm_num [massHO, net, mixture, hydrogen, oxygen, amount, Finset.sum_insert]

/-- FD-06 applied to the combustion pathway: the product state keeps the mass `36`. -/
example : (∑ q ∈ ({1, 8} : Finset Qty), massHO q * (net (mixture ++ combustion) q : ℝ)) =
    ∑ q ∈ ({1, 8} : Finset Qty), massHO q * (net mixture q : ℝ) :=
  reachable_atomic_mass_conserved _ massHO combustion_library burn

/-- FD-06 applied to four water molecules: the hydrogen mass fraction equals that of one
molecule, `2/18`. -/
example :
    (massHO 1 * (net [(4, water)] 1 : ℝ)) /
        (∑ k ∈ ({1, 8} : Finset Qty), massHO k * (net [(4, water)] k : ℝ)) =
      (massHO 1 * (amount water.formula 1 : ℝ)) /
        (∑ k ∈ ({1, 8} : Finset Qty), massHO k * (amount water.formula k : ℝ)) :=
  pure_species_mass_fraction _ massHO water 1 4 (by norm_num)
    (by norm_num [massHO, water, amount, Finset.sum_insert])

end Coelestis.Foundations
