import CoelestisStatements.Foundations.StoichiometricMassConservation
import CoelestisStatements.Foundations.DefiniteProportionsScope

/-!
# Whole-state mass and definite proportions for BioCore (FD-03)

A formula unit contributes its resolved atomic counts weighted by fixed element masses.
BioCore quantities 1 through 118 are elements. Charge and unresolved group labels carry no
weight in this projection. Summing over a formal species inventory gives exactly the element-
weighted native net counts, so a balanced reachable path preserves the entire resolved mass.
For nonnegative samples with a positive count and positive element masses, all elemental mass
fractions coincide exactly when the element count vectors differ by a positive scale. This
gives the definite-proportions criterion for fixed-composition (daltonide) samples; the imported
composition-range result gives the contrasting case of variable stoichiometry.

The resolved sum measures total additive atomic mass for fully specified formulas. It does not
supply the elemental masses of unexpanded groups, account for isotopes or mass changes due to
binding and ionization, or assert that a phase must have fixed composition.

Catalogue id: FD-03. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Foundations

open BioCore
open scoped BigOperators

/-- The atomic numbers in BioCore's quantity convention, inclusive. -/
def bioCoreAtomicNumbers : Finset Qty :=
  Finset.Icc 1 118

/-- Additive mass of the resolved atoms listed in a BioCore species formula unit. -/
noncomputable def bioCoreSpeciesMass (mass : Qty → ℝ) (s : Species) : ℝ :=
  (s.formula.map fun (q, n) =>
    if q ∈ bioCoreAtomicNumbers then mass q * (n : ℝ) else 0).sum

/-- The sum of the resolved species masses weighted by the native inventory coefficients. -/
noncomputable def bioCoreStateMass (mass : Qty → ℝ) (a : FSum) : ℝ :=
  (a.map fun (c, s) => (c : ℝ) * bioCoreSpeciesMass mass s).sum

/-- Summing resolved formula rows agrees with the weighted native per-element amounts. -/
theorem bioCoreSpeciesMass_eq_amount (mass : Qty → ℝ) (s : Species) :
    bioCoreSpeciesMass mass s =
      ∑ q ∈ bioCoreAtomicNumbers, mass q * (amount s.formula q : ℝ) := by
  sorry

/-- Whole-inventory mass computed by species equals its weighted native element inventory. -/
theorem bioCoreStateMass_eq_net (mass : Qty → ℝ) (a : FSum) :
    bioCoreStateMass mass a =
      ∑ q ∈ bioCoreAtomicNumbers, mass q * (net a q : ℝ) := by
  sorry

/-- Balanced feasible paths preserve the additive atomic mass of the whole resolved inventory. -/
theorem bioCoreStateMass_conserved (mass : Qty → ℝ)
    {L : List FSum} (hLibrary : ∀ r ∈ L, Balanced r) {a b : FSum} (hReach : Reach L a b) :
    bioCoreStateMass mass b = bioCoreStateMass mass a := by
  sorry

/-- For nonnegative, nonzero element inventories, the vector of mass fractions determines
the vector of element counts up to a common positive factor. -/
theorem elementalMassFractions_eq_iff {ε : Type*} (elements : Finset ε)
    (mass a b : ε → ℝ) (hMass : ∀ q ∈ elements, 0 < mass q)
    (ha : ∀ q ∈ elements, 0 ≤ a q) (hb : ∀ q ∈ elements, 0 ≤ b q)
    (haNonzero : ∃ q ∈ elements, 0 < a q) (hbNonzero : ∃ q ∈ elements, 0 < b q) :
    (∀ q ∈ elements,
      mass q * a q / (∑ k ∈ elements, mass k * a k) =
        mass q * b q / (∑ k ∈ elements, mass k * b k)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ elements, a q = c * b q := by
  sorry

/-- The fraction of each resolved element in a BioCore state agrees between two samples
exactly when their native element counts are positively proportional. -/
theorem bioCoreStateMassFractions_eq_iff (mass : Qty → ℝ) (a b : FSum)
    (hMass : ∀ q ∈ bioCoreAtomicNumbers, 0 < mass q)
    (ha : ∀ q ∈ bioCoreAtomicNumbers, 0 ≤ net a q)
    (hb : ∀ q ∈ bioCoreAtomicNumbers, 0 ≤ net b q)
    (haNonzero : ∃ q ∈ bioCoreAtomicNumbers, 0 < net a q)
    (hbNonzero : ∃ q ∈ bioCoreAtomicNumbers, 0 < net b q) :
    (∀ q ∈ bioCoreAtomicNumbers,
      mass q * (net a q : ℝ) / bioCoreStateMass mass a =
        mass q * (net b q : ℝ) / bioCoreStateMass mass b) ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ q ∈ bioCoreAtomicNumbers, (net a q : ℝ) = c * (net b q : ℝ) := by
  sorry

end Coelestis.Foundations
