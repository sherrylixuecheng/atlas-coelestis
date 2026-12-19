import Mathlib

/-!
# CP-08 · Asano contraction on an arbitrary finite coefficient array

A variable is labelled by a binary occupation. Identifying two
half-edge occupations retains exactly their equal-occupation
coefficients and drops the second variable. Open-disc stability is
preserved by this operation on the full binary coefficient array,
so it can be applied to successive half-edge merges. The separate
edge polynomial lemma proves stability for a ferromagnetic bond.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def leeYangCoeffEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (C : (ι → Bool) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ σ : ι → Bool, C σ * ∏ k ∈ S, if σ k then z k else 1

theorem leeYang_coefficient_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (C : (ι → Bool) → ℂ)
    (hstab : ∀ z : ι → ℂ, (∀ k, ‖z k‖ < 1) → leeYangCoeffEval S C z ≠ 0)
    (z : ι → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    leeYangCoeffEval (S.erase j) (fun σ => if σ i = σ j then C σ else 0) z ≠ 0 := by
  sorry
theorem leeYang_ferromagnetic_edge_stable (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 + (a : ℂ) * x + ((a : ℂ) + x) * y ≠ 0 := by
  sorry
end Coelestis.CriticalPhenomena
