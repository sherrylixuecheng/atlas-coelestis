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
  classical
  by_contra hNoBound
  push_neg at hNoBound
  let S (n : ℕ) : Set N := {v | endpoint (v, n) ∈ H}
  have hClosed (n : ℕ) : IsClosed (S n) :=
    hH.preimage (hEndpoint.comp (continuous_id.prodMk continuous_const))
  have hFinite (F : Finset ℕ) : (K ∩ ⋂ n ∈ F, S n).Nonempty := by
    obtain ⟨v, hv, t, ht, hKeep⟩ := hNoBound (F.sup id)
    refine ⟨v, hv, mem_iInter₂.mpr (fun n hn => ?_)⟩
    have hCast : (n : ℝ) ≤ (F.sup id : ℕ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := id) hn)
    exact hNoReentry v hv n t (Nat.cast_nonneg _) (hCast.trans ht) hKeep
  obtain ⟨v, hv, hAll⟩ := hK.inter_iInter_nonempty S hClosed hFinite
  obtain ⟨t, ht0, ht⟩ := hExit v hv
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ht (hNoReentry v hv t n ht0 hn.le (mem_iInter.mp hAll n))

/-- Every closed horismos point lies in a single compact affine slab. -/
theorem hawking_penrose_horismos_compact_of_exit
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {K : Set N} (hK : IsCompact K) {H : Set M} (hH : IsClosed H)
    (endpoint : N × ℝ → M) (hEndpoint : Continuous endpoint)
    (hExit : ∀ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v, t) ∉ H)
    (hNoReentry : ∀ v ∈ K, ∀ s t : ℝ, 0 ≤ s → s ≤ t → endpoint (v, t) ∈ H → endpoint (v, s) ∈ H)
    (hCovered : ∀ x ∈ H, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v, t) = x) :
    IsCompact H := by
  obtain ⟨n, hn⟩ := hawking_penrose_uniform_exit hK hH endpoint hEndpoint hExit hNoReentry
  have hSlab : IsCompact (Icc (0 : ℝ) (n : ℝ)) := isCompact_Icc
  refine ((hK.prod hSlab).image hEndpoint).of_isClosed_subset
    hH (fun x hx => ?_)
  obtain ⟨v, hv, t, ht, he⟩ := hCovered x hx
  have hBound : t ≤ (n : ℝ) := by
    by_contra! h
    exact hn v hv t h.le (he.symm ▸ hx)
  exact ⟨(v, t), ⟨hv, ht, hBound⟩, he⟩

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
  exact ⟨hFuture s hs, fun h => ht.2 (hPushUp _ h _ (hCausal s t hs hst))⟩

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
  refine hawking_penrose_horismos_compact_of_exit hK (hJ.inter hI.isClosed_compl) γ hγ
    ?_ ?_ hCover
  · intro v hv
    obtain ⟨t, ht, htI⟩ := hEntry v hv
    exact ⟨t, ht, fun h => h.2 htI⟩
  · intro v hv s t hs hst ht
    exact hawking_penrose_nonreentry_of_push_up causal (fun u => γ (v, u))
      (hFuture v hv) (hCausal v hv) hPushUp hs hst ht

end Coelestis.GeneralRelativity

end
