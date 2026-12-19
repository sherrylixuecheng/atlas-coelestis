import Coelestis.GeneralRelativity.HawkingPenrosePushUpCut
import Coelestis.GeneralRelativity.PenroseSingularity

/-!
# GR-14 · Chronological exit from null Raychaudhuri focusing

A null generator with negative initial expansion cannot stay in horismos
beyond the affine focusing bound while its expansion remains regular.
Causal push-up propagates membership at a late endpoint backwards.
Regular expansion before a horismos endpoint and the push-up law are inputs.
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
  by_contra hNot
  have hT := (div_pos hm ha).le.trans hLate.le
  have hBoundary : γ T ∈ J \ I := ⟨hFuture T hT, hNot⟩
  obtain ⟨θ, dθ, hInitial, hDeriv, hRiccati⟩ :=
    hExpansion T hT fun s hs =>
      hawking_penrose_nonreentry_of_push_up causal γ hFuture hCausal hPushUp
        hs.1 hs.2 hBoundary
  exact hLate.not_ge (penrose_affine_bound hm ha hInitial hDeriv hRiccati)

end Coelestis.GeneralRelativity
