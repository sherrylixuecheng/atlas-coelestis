import Coelestis.Foundations.StoichiometricMassConservation
import Coelestis.Foundations.DefiniteProportionsScope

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
  unfold bioCoreSpeciesMass
  generalize s.formula = formula
  induction formula with
  | nil => simp [amount]
  | cons row tail ih =>
    obtain ⟨q, n⟩ := row
    rw [List.map_cons, List.sum_cons, ih]
    simp only [amount, Int.cast_add, mul_add, Finset.sum_add_distrib, Int.cast_ite,
      Int.cast_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]

/-- Whole-inventory mass computed by species equals its weighted native element inventory. -/
theorem bioCoreStateMass_eq_net (mass : Qty → ℝ) (a : FSum) :
    bioCoreStateMass mass a =
      ∑ q ∈ bioCoreAtomicNumbers, mass q * (net a q : ℝ) := by
  induction a with
  | nil => simp [bioCoreStateMass, net]
  | cons entry tail ih =>
    obtain ⟨c, s⟩ := entry
    change (c : ℝ) * bioCoreSpeciesMass mass s + bioCoreStateMass mass tail = _
    rw [bioCoreSpeciesMass_eq_amount, ih]
    simp only [net, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm (c : ℝ)]

/-- Balanced feasible paths preserve the additive atomic mass of the whole resolved inventory. -/
theorem bioCoreStateMass_conserved (mass : Qty → ℝ)
    {L : List FSum} (hLibrary : ∀ r ∈ L, Balanced r) {a b : FSum} (hReach : Reach L a b) :
    bioCoreStateMass mass b = bioCoreStateMass mass a := by
  rw [bioCoreStateMass_eq_net, bioCoreStateMass_eq_net]
  exact reachable_atomic_mass_conserved bioCoreAtomicNumbers mass hLibrary hReach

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
  let A := ∑ k ∈ elements, mass k * a k
  let B := ∑ k ∈ elements, mass k * b k
  have hA : 0 < A := by
    obtain ⟨q, hq, hqPos⟩ := haNonzero
    exact Finset.sum_pos' (fun k hk => mul_nonneg (hMass k hk).le (ha k hk))
      ⟨q, hq, mul_pos (hMass q hq) hqPos⟩
  have hB : 0 < B := by
    obtain ⟨q, hq, hqPos⟩ := hbNonzero
    exact Finset.sum_pos' (fun k hk => mul_nonneg (hMass k hk).le (hb k hk))
      ⟨q, hq, mul_pos (hMass q hq) hqPos⟩
  change (∀ q ∈ elements, mass q * a q / A = mass q * b q / B) ↔ _
  constructor
  · intro hf
    refine ⟨A / B, div_pos hA hB, fun q hq => ?_⟩
    have hCross := (div_eq_div_iff hA.ne' hB.ne').mp (hf q hq)
    have hCounts : a q * B = b q * A := by
      apply mul_left_cancel₀ (hMass q hq).ne'
      simpa only [mul_assoc] using hCross
    rw [div_mul_eq_mul_div₀]
    exact (eq_div_iff hB.ne').2 (by simpa only [mul_comm A (b q)] using hCounts)
  · rintro ⟨c, _, hScale⟩ q hq
    have hWeighted : A = c * B := by
      dsimp only [A, B]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [hScale k hk]; ring
    apply (div_eq_div_iff hA.ne' hB.ne').2
    rw [hWeighted, hScale q hq]
    ring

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
  rw [bioCoreStateMass_eq_net, bioCoreStateMass_eq_net]
  obtain ⟨qa, hqa, hqaPos⟩ := haNonzero
  obtain ⟨qb, hqb, hqbPos⟩ := hbNonzero
  exact elementalMassFractions_eq_iff _ mass _ _ hMass
    (fun q hq => by exact_mod_cast ha q hq)
    (fun q hq => by exact_mod_cast hb q hq)
    ⟨qa, hqa, by exact_mod_cast hqaPos⟩ ⟨qb, hqb, by exact_mod_cast hqbPos⟩

end Coelestis.Foundations
