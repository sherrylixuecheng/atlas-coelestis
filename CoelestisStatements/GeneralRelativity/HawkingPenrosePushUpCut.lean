import Mathlib

/-!
# GR-14 · Uniform escape from a closed horismos

Suppose all points of a closed horismos are reached by a continuous
family of complete generators parametrized by compact initial labels.
Each generator leaves the horismos at some finite parameter and cannot
reenter. Compactness gives a uniform exit bound without a uniform
pointwise curvature inequality. The horismos is then a closed subset
of the image of a compact affine slab. The generator representation,
individual exit and nonreentry are explicit geometric assumptions.
-/

section

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

/-- Closed survival sets and compact labels make individual cut times uniform. -/
theorem hawking_penrose_uniform_exit {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {K : Set N} (hK : IsCompact K) {H : Set M} (hH : IsClosed H)
    (endpoint : N × ℝ → M) (hEndpoint : Continuous endpoint)
    (hExit : ∀ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v, t) ∉ H)
    (hNoReentry : ∀ v ∈ K, ∀ s t : ℝ, 0 ≤ s → s ≤ t → endpoint (v, t) ∈ H → endpoint (v, s) ∈ H) :
    ∃ n : ℕ, ∀ v ∈ K, ∀ t : ℝ, (n : ℝ) ≤ t → endpoint (v, t) ∉ H := by
  sorry

/-- Every closed horismos point lies in a single compact affine slab. -/
theorem hawking_penrose_horismos_compact_of_exit
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {K : Set N} (hK : IsCompact K) {H : Set M} (hH : IsClosed H)
    (endpoint : N × ℝ → M) (hEndpoint : Continuous endpoint)
    (hExit : ∀ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v, t) ∉ H)
    (hNoReentry : ∀ v ∈ K, ∀ s t : ℝ, 0 ≤ s → s ≤ t → endpoint (v, t) ∈ H → endpoint (v, s) ∈ H)
    (hCovered : ∀ x ∈ H, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v, t) = x) :
    IsCompact H := by
  sorry

end Coelestis.GeneralRelativity

end

/-!
# GR-14 · Nonreentry of the future horismos from causal push-up

Later points on a future-directed causal generator stay in the causal
future. Once such a generator reaches the chronological future, the
push-up property therefore keeps it there. This yields nonreentry and
reduces compactness to individual chronological entry, a continuous
generator representation and compact initial labels.
-/

section

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set

/-- Chronological push-up along a future-directed causal generator implies
the backwards persistence of horismos membership along that generator. -/
theorem hawking_penrose_nonreentry_of_push_up {M : Type*}
    (causal : M → M → Prop) {I J : Set M} (γ : ℝ → M)
    (hFuture : ∀ s, 0 ≤ s → γ s ∈ J)
    (hCausal : ∀ s t, 0 ≤ s → s ≤ t → causal (γ s) (γ t))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : γ t ∈ J \ I) :
    γ s ∈ J \ I := by
  sorry

/-- Individual chronological entry yields a compact future horismos under
the generator, closure and push-up hypotheses. -/
theorem hawking_penrose_horismos_compact_of_push_up
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (causal : M → M → Prop) {I J : Set M} (hI : IsOpen I) (hJ : IsClosed J)
    {K : Set N} (hK : IsCompact K) (γ : N × ℝ → M) (hγ : Continuous γ)
    (hFuture : ∀ v ∈ K, ∀ t, 0 ≤ t → γ (v, t) ∈ J)
    (hCausal : ∀ v ∈ K, ∀ s t, 0 ≤ s → s ≤ t → causal (γ (v, s)) (γ (v, t)))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    (hEntry : ∀ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ γ (v, t) ∈ I)
    (hCover : ∀ x ∈ J \ I, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ γ (v, t) = x) :
    IsCompact (J \ I) := by
  sorry

end Coelestis.GeneralRelativity

end
