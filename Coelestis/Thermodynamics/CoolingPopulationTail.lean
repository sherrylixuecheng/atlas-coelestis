import Mathlib

/-!
# TH-35 · Cooling bound by the tail of the input populations

The probability of reaching the accessible system-ground slots is
weighted by capture fractions w. Each fraction lies in [0,1], and their
sum is bounded by the number of accessible slots. The optimal upper
bound on captured probability is the sum of the largest populations up
to that capacity. This permits arbitrary nonuniform or zero populations
and proves a tail bound, including when a uniform floor is too small.
The accessible capacity itself is an input.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Finset
/-- A threshold separating the highest populations certifies their optimality
under the capture constraints. -/
theorem cooling_population_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p w : ι → ℝ) (best : Finset ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hcapacity : ∑ i, w i ≤ best.card)
    (hbest : ∀ i ∈ best, τ ≤ p i) (hrest : ∀ i ∈ bestᶜ, p i ≤ τ) :
    ∑ i ∈ bestᶜ, p i ≤ ∑ i, p i * (1 - w i) := by
  have hIn : (∑ i ∈ best, τ * (1 - w i)) ≤ ∑ i ∈ best, p i * (1 - w i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hbest i hi) (sub_nonneg.mpr (hw1 i))
  have hOut : (∑ i ∈ bestᶜ, p i * w i) ≤ ∑ i ∈ bestᶜ, τ * w i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrest i hi) (hw0 i)
  have hbudget : (∑ i ∈ bestᶜ, w i) ≤ ∑ i ∈ best, (1 - w i) := by
    rw [sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [← sum_add_sum_compl best w] at hcapacity
    linarith
  have hScaled := mul_le_mul_of_nonneg_left hbudget hτ
  simp only [mul_sum] at hScaled
  have hId : ∑ i ∈ bestᶜ, p i * (1 - w i) =
      (∑ i ∈ bestᶜ, p i) - ∑ i ∈ bestᶜ, p i * w i := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [← sum_add_sum_compl best (fun i => p i * (1 - w i)), hId]
  linarith

end Coelestis.Thermodynamics
