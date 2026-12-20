import CoelestisStatements.Thermodynamics.CoolingSupportCapacity

/-!
# TH-23 · Cooling capacity with transition-specific access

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
  let N := T.biUnion allowed
  have hSub : N ⊆ G := by
    intro j hj
    obtain ⟨i, _, hj'⟩ := mem_biUnion.mp hj
    exact hAllowed i hj'
  have hRowT (j : κ) (hj : j ∈ N) : ∑ i ∈ T, P j i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => hP j i)).trans (hRow j (hSub hj))
  have hBound := cooling_ground_capacity T N P hCol hRowT
  have hGC : Gᶜ ⊆ Nᶜ := fun j hj => mem_compl.mpr fun hn => (mem_compl.mp hj) (hSub hn)
  have hSum (i : ι) (hi : i ∈ T) : ∑ j ∈ Gᶜ, P j i = ∑ j ∈ Nᶜ, P j i := by
    apply sum_subset hGC
    intro j hj hj'
    exact hSupport j (by simpa using hj') i (fun hjAllowed => (mem_compl.mp hj)
      (mem_biUnion.mpr ⟨i, hi, hjAllowed⟩))
  change m * ((T.card : ℝ) - N.card) ≤ _
  refine (mul_le_mul_of_nonneg_left hBound hm).trans ?_
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine (sum_le_sum (fun i hi => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun i _ _ => sum_nonneg fun j _ => mul_nonneg (hp i) (hP j i)))
  rw [← hSum i hi, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hMin i hi) (hP j i)

/-- The exact condition for grounding all occupied inputs by distinct accessible outputs. -/
theorem cooling_distinct_ground_assignment_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (allowed : ι → Finset κ) :
    (∃ f : ι → κ, Function.Injective f ∧ ∀ i, f i ∈ allowed i) ↔
      ∀ T : Finset ι, T.card ≤ (T.biUnion allowed).card := by
  exact (all_card_le_biUnion_card_iff_existsInjective' allowed).symm

end Coelestis.Thermodynamics
