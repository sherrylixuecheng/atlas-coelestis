import CoelestisStatements.GeneralRelativity.HawkingPenrosePushUpCut
import CoelestisStatements.GeneralRelativity.PenroseSingularity

/-!
# GR-52.1–GR-52.2 · Chronological exit from null Raychaudhuri focusing

A null generator with negative initial expansion cannot stay in horismos
beyond the affine focusing bound while its expansion remains regular.
Causal push-up propagates membership at a late endpoint backwards.
Regular expansion before a horismos endpoint and the push-up law are inputs.
The exact reciprocal expansion on the ordered real line gives an abstract
counterexample at equality. The derivative condition stops before the endpoint.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set

/-- The generator enters the chronological future beyond its affine focusing bound. -/
theorem hawking_penrose_chronological_exit_of_riccati
    {M : Type*} {I J : Set M} (causal : M → M → Prop) (γ : ℝ → M)
    (hFuture : ∀ s, 0 ≤ s → γ s ∈ J)
    (hCausal : ∀ s t, 0 ≤ s → s ≤ t → causal (γ s) (γ t))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hExpansion : ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, γ s ∈ J \ I) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -a ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s)^2 / m))
    {T : ℝ} (hLate : m / a < T) : γ T ∈ I := by
  sorry


/-- The ordered real line satisfies all abstract exit hypotheses with unit parameters,
but the generator remains outside the exit set at the focusing bound. -/
theorem hawking_penrose_chronological_exit_riccati_sharp :
    (∀ s : ℝ, 0 ≤ s → id s ∈ (univ : Set ℝ)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → id s ≤ id t) ∧
    (∀ p ∈ Ioi (1 : ℝ), ∀ q, p ≤ q → q ∈ Ioi (1 : ℝ)) ∧
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
    (∀ T : ℝ, 0 ≤ T → (∀ s ∈ Icc 0 T, id s ∈ (univ : Set ℝ) \ Ioi 1) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -1 ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s)^2 / 1)) ∧
    id ((1 : ℝ) / 1) ∉ Ioi (1 : ℝ) := by
  sorry

end Coelestis.GeneralRelativity
