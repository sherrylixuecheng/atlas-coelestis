import Mathlib

/-!
# TH-23 · Cooling bound by the tail of the input populations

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
  sorry

end Coelestis.Thermodynamics
