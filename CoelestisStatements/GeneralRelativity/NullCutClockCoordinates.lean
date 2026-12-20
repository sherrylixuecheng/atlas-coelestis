import Mathlib

/-!
# GR-27 · Continuity of transport between regular horizon cuts

A continuous family of strictly monotone generator clocks has continuous
hitting parameters at a fixed cut, whenever every generator hits that cut.
Joint continuity gives uniform sign changes at two nearby fixed parameters.
This supplies continuity of the cut transport in the parametrized region.
General horizons still require a construction of the generator charts and
a proof of their coverage.
-/

section

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter

/-- Continuous dependence of a strictly monotone crossing on its label. -/
theorem null_cut_continuous_hitting {L : Type*} [TopologicalSpace L]
    (clock : L × ℝ → ℝ) (hClock : Continuous clock) (b : ℝ)
    (hStrict : ∀ x, StrictMono (fun t => clock (x, t))) (hit : L → ℝ)
    (hHit : ∀ x, clock (x, hit x) = b) : Continuous hit := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.2
  constructor
  · intro a ha
    have hBelow : clock (x, a) < b := by
      rw [← hHit x]
      exact hStrict x ha
    have hNear : ∀ᶠ y in nhds x, clock (y, a) < b :=
      ((hClock.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
        (gt_mem_nhds hBelow)
    filter_upwards [hNear] with y hy
    apply (hStrict y).lt_iff_lt.mp
    change clock (y, a) < clock (y, hit y)
    rw [hHit y]
    exact hy
  · intro a ha
    have hAbove : b < clock (x, a) := by
      rw [← hHit x]
      exact hStrict x ha
    have hNear : ∀ᶠ y in nhds x, b < clock (y, a) :=
      ((hClock.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
        (lt_mem_nhds hAbove)
    filter_upwards [hNear] with y hy
    apply (hStrict y).lt_iff_lt.mp
    change clock (y, hit y) < clock (y, a)
    rw [hHit y]
    exact hy

/-- A compact old cut has a compact transported image under the disjoint
generator model. The same map is injective on generator labels. -/
theorem null_cut_compact_transport {L X : Type*} [TopologicalSpace L] [TopologicalSpace X]
    {K : Set L} (hK : IsCompact K) (γ : L × ℝ → X) (hγ : Continuous γ)
    (τ : X → ℝ) (hτ : Continuous τ) (b : ℝ)
    (hStrict : ∀ x, StrictMono (fun t => τ (γ (x, t))))
    (hit : L → ℝ) (hHit : ∀ x, τ (γ (x, hit x)) = b)
    (hDisjoint : ∀ x y s t, γ (x, s) = γ (y, t) → x = y) :
    IsCompact ((fun x => γ (x, hit x)) '' K) ∧
      Function.Injective (fun x => γ (x, hit x)) := by
  have hContinuous : Continuous hit :=
    null_cut_continuous_hitting (τ ∘ γ) (hτ.comp hγ) b hStrict hit hHit
  refine ⟨hK.image (hγ.comp (continuous_id.prodMk hContinuous)), ?_⟩
  intro x y h
  exact hDisjoint x y (hit x) (hit y) h

end Coelestis.GeneralRelativity

end

/-!
# GR-27 · Clock coordinates on a parametrized horizon slab

When each strictly increasing generator clock covers a chosen set of
levels, replacing affine time by level gives continuous product coordinates
jointly in the label and the level. A geometric parametrization of the
generators is still required to transfer these coordinates to a horizon.
-/

section

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Reparametrize by the clock simultaneously on every level in the slab. -/
theorem null_cut_clock_coordinates {L : Type*} [TopologicalSpace L]
    (clock : L × ℝ → ℝ) (hClock : Continuous clock)
    (hStrict : ∀ x, StrictMono (fun t => clock (x, t)))
    (B : Set ℝ) (hCoverage : ∀ x (b : B), ∃ t, clock (x, t) = b) :
    ∃ hit : L × B → ℝ, Continuous hit ∧
      (∀ p : L × B, clock (p.1, hit p) = p.2) ∧
      ∀ x (b : B) t, clock (x, t) = b → hit (x, b) = t := by
  have hExists (p : L × B) : ∃ t, clock (p.1, t) = p.2 := hCoverage p.1 p.2
  choose hit hHit using hExists
  let centered : (L × B) × ℝ → ℝ := fun q => clock (q.1.1, q.2) - q.1.2
  have hCentered : Continuous centered := by
    exact (hClock.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hMono (p : L × B) : StrictMono (fun t => centered (p, t)) :=
    fun _ _ h => sub_lt_sub_right (hStrict p.1 h) _
  have hZero (p : L × B) : centered (p, hit p) = 0 := by
    change clock (p.1, hit p) - (p.2 : ℝ) = 0
    rw [hHit, sub_self]
  exact ⟨hit, null_cut_continuous_hitting centered hCentered 0 hMono hit hZero, hHit,
    fun x b t ht => (hStrict x).injective ((hHit (x, b)).trans ht.symm)⟩

/-- Label and clock level form a homeomorphic parametrization of the slab. -/
theorem null_cut_clock_slab_homeomorph {L : Type*} [TopologicalSpace L]
    (clock : L × ℝ → ℝ) (hClock : Continuous clock)
    (hStrict : ∀ x, StrictMono (fun t => clock (x, t)))
    (B : Set ℝ) (hCoverage : ∀ x (b : B), ∃ t, clock (x, t) = b) :
    ∃ e : {q : L × ℝ // clock q ∈ B} ≃ₜ (L × B),
      ∀ q, (e q).1 = q.1.1 ∧ ((e q).2 : ℝ) = clock q := by
  obtain ⟨hit, hContinuous, hHit, hUnique⟩ :=
    null_cut_clock_coordinates clock hClock hStrict B hCoverage
  refine ⟨{
    toFun := fun q => (q.1.1, ⟨clock q, q.2⟩)
    invFun := fun p => ⟨(p.1, hit p), by rw [hHit]; exact p.2.2⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
  · intro q
    apply Subtype.ext
    exact Prod.ext rfl (hUnique q.1.1 ⟨clock q, q.2⟩ q.1.2 rfl)
  · intro p
    exact Prod.ext rfl (Subtype.ext (hHit p))
  · exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((hClock.comp continuous_subtype_val).subtype_mk _)
  · exact (continuous_fst.prodMk hContinuous).subtype_mk _

end Coelestis.GeneralRelativity

end
