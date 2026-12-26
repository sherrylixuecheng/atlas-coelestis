import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import CoelestisStatements.Surface.ReversibleSabatierCycle

/-!
# SF-07 · The volcano optimum of the reversible two-step cycle

**Theory.** `x` is the reduced binding descriptor. Both steps follow linear free-energy relations
and share the thermodynamics of the intermediate: with transfer coefficients `α, β`,
`kf₁ = A e^{α x}`, `kb₁ = A' e^{-(1-α) x}`, `kf₂ = B e^{-β x}`, `kb₂ = B' e^{(1-β) x}`.
The product `(kf₁/kb₁)(kf₂/kb₂) = A B/(A' B')` does not depend on `x`, as the overall reaction
free energy requires. The turnover is `reversibleTurnover` (SF-22), derived there from the site
balance; no maximum-barrier rule is used.

**Result.** If `A' B' < A B` (net forward affinity) and the exponents allow growth on both sides,
`(0 < β ∨ α < 1) ∧ (0 < α ∨ β < 1)`, the turnover has a unique global maximum in `x`. For
`α, β ∈ [0, 1]` the condition excludes only `(α, β) = (1, 0)` and `(0, 1)`; at `(1, 0)` the
turnover is strictly increasing and there is no optimum (`reversible_no_optimum`).

**Proof sketch.** `(A B - A' B')/r` equals
`B' e^{(1-α)x} + A e^{βx} + B e^{-αx} + A' e^{-(1-β)x}`, a sum of exponentials with positive
weights and exponents of both signs. Such a sum is continuous, tends to infinity at both ends,
and satisfies the strict midpoint inequality.

**Not covered.** Competitive adsorption, lateral interactions, the origin of the linear relations.
Catalogue id: SF-07 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Filter Topology

/-- Turnover of the reversible cycle along a linear free-energy family. -/
noncomputable def volcanoTurnover (A A' B B' α β x : ℝ) : ℝ :=
  reversibleTurnover (A * Real.exp (α * x)) (A' * Real.exp (-((1 - α) * x)))
    (B * Real.exp (-(β * x))) (B' * Real.exp ((1 - β) * x))

/-- A positive combination of exponentials with exponents of both signs has a unique global
minimum point. -/
theorem expSum_unique_min {ι : Type*} [Fintype ι] (w s : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hUp : ∃ i, 0 < s i) (hDown : ∃ i, s i < 0) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
      ∑ i, w i * Real.exp (s i * x₀) < ∑ i, w i * Real.exp (s i * x) := by
  sorry

/-- The reciprocal turnover is a positive combination of four exponentials. -/
theorem volcanoTurnover_eq (A A' B B' α β x : ℝ) :
    volcanoTurnover A A' B B' α β x = (A * B - A' * B') /
      (B' * Real.exp ((1 - α) * x) + A * Real.exp (β * x) + B * Real.exp (-(α * x)) +
        A' * Real.exp (-((1 - β) * x))) := by
  sorry

/-- **Volcano for the full reversible cycle.** -/
theorem reversible_volcano_unique_max {A A' B B' α β : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hB : 0 < B) (hB' : 0 < B') (hAffinity : A' * B' < A * B)
    (hUp : 0 < β ∨ α < 1) (hDown : 0 < α ∨ β < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
      volcanoTurnover A A' B B' α β x < volcanoTurnover A A' B B' α β x₀ := by
  sorry

/-- At `α = 1`, `β = 0` the turnover increases with `x` and no optimum exists. -/
theorem reversible_no_optimum {A A' B B' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hB : 0 < B) (hB' : 0 < B') (hAffinity : A' * B' < A * B) :
    StrictMono (volcanoTurnover A A' B B' 1 0) := by
  sorry

end Coelestis.Surface
