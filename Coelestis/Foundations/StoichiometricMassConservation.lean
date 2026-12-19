import BioCore.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Stoichiometric mass conservation (FD-06)

The ideal additive mass of a state is the sum of atomic masses weighted by the
element counts already tracked by BioCore. Atom conservation along a balanced
path therefore implies mass conservation. For samples of a single molecular
species with fixed composition, scaling the molecule count keeps each element's
mass fraction invariant.
-/

set_option autoImplicit false

namespace Coelestis.Foundations

open Finset BioCore

/-- Balanced reaction pathways preserve any additive atomic mass inventory. -/
theorem reachable_atomic_mass_conserved (elements : Finset Qty) (mass : Qty → ℝ)
    {L : List FSum} (hLibrary : ∀ r ∈ L, Balanced r) {a b : FSum} (hReach : Reach L a b) :
    (∑ q ∈ elements, mass q * (net b q : ℝ)) =
      ∑ q ∈ elements, mass q * (net a q : ℝ) := by
  exact sum_congr rfl fun q _ => by rw [reach_conserves hLibrary hReach q]

/-- An elemental mass fraction is independent of the size of a positive sample of one species. -/
theorem pure_species_mass_fraction (elements : Finset Qty) (mass : Qty → ℝ)
    (s : Species) (q : Qty) (N : ℤ) (hN : 0 < N)
    (hMass : (∑ k ∈ elements, mass k * (amount s.formula k : ℝ)) ≠ 0) :
    (mass q * (net [(N, s)] q : ℝ)) /
        (∑ k ∈ elements, mass k * (net [(N, s)] k : ℝ)) =
      (mass q * (amount s.formula q : ℝ)) /
        (∑ k ∈ elements, mass k * (amount s.formula k : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN.ne'
  simp only [net, add_zero, Int.cast_mul]
  have hSum : (∑ k ∈ elements, mass k * ((N : ℝ) * (amount s.formula k : ℝ))) =
      (N : ℝ) * ∑ k ∈ elements, mass k * (amount s.formula k : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [hSum]
  field_simp

end Coelestis.Foundations
