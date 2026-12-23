import CoelestisStatements.Thermodynamics.CoolingSupportCapacity

/-!
# TH-38 · Cooling capacity with transition-specific access

A separate allowed ground-output set is given for each occupied input.
A Hall deficit on any subset of inputs forces residual excitation,
including when the union over every input has enough total slots.
Conversely, Hall's theorem gives an injective assignment of all
inputs to accessible ground slots if every subset has sufficient
capacity. This is exact for the finite transition-capacity model.
The model does not construct a Hamiltonian protocol or bound its duration.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Finset

/-- Every deficient subset gives a model-independent excitation floor. -/
theorem cooling_hall_deficit {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (T : Finset ι) (G : Finset κ) (allowed : ι → Finset κ) (P : κ → ι → ℝ) (p : ι → ℝ)
    (hAllowed : ∀ i, allowed i ⊆ G) (hSupport : ∀ j ∈ G, ∀ i, j ∉ allowed i → P j i = 0)
    (hP : ∀ j i, 0 ≤ P j i) (hp : ∀ i, 0 ≤ p i)
    (hCol : ∀ i ∈ T, ∑ j, P j i = 1)
    (hRow : ∀ j ∈ G, ∑ i, P j i ≤ 1)
    (m : ℝ) (hm : 0 ≤ m) (hMin : ∀ i ∈ T, m ≤ p i) :
    m * ((T.card : ℝ) - (T.biUnion allowed).card) ≤
      ∑ j ∈ Gᶜ, ∑ i, p i * P j i := by
  sorry

/-- The exact condition for grounding all occupied inputs by distinct accessible outputs. -/
theorem cooling_distinct_ground_assignment_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (allowed : ι → Finset κ) :
    (∃ f : ι → κ, Function.Injective f ∧ ∀ i, f i ∈ allowed i) ↔
      ∀ T : Finset ι, T.card ≤ (T.biUnion allowed).card := by
  sorry

end Coelestis.Thermodynamics
