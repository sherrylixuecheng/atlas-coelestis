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
  sorry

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
  sorry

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
  sorry

/-- Label and clock level form a homeomorphic parametrization of the slab. -/
theorem null_cut_clock_slab_homeomorph {L : Type*} [TopologicalSpace L]
    (clock : L × ℝ → ℝ) (hClock : Continuous clock)
    (hStrict : ∀ x, StrictMono (fun t => clock (x, t)))
    (B : Set ℝ) (hCoverage : ∀ x (b : B), ∃ t, clock (x, t) = b) :
    ∃ e : {q : L × ℝ // clock q ∈ B} ≃ₜ (L × B),
      ∀ q, (e q).1 = q.1.1 ∧ ((e q).2 : ℝ) = clock q := by
  sorry

end Coelestis.GeneralRelativity

end
