import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LimitCurve
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# GR-14 · The horismos of an achronal set without edge

Use the standard local timelike bypass definition of the edge. A
causal curve from the closed achronal source to an exterior horismos
point has a last source hit. Immediately after this hit the curve
is outside the chronological future of the source. Push-up and
strong causality produce a timelike bypass of the last hit in every
open neighborhood, contradicting edgelessness.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Chronology through an open neighborhood is witnessed by an actual timelike segment
    whose full image stays in the neighborhood. -/
def hawkingPenroseChronoIn (C : ConeStructure I M) (U : Set M) (p q : M) : Prop :=
  ∃ γ : ℝ → M, C.IsTimelikeCurveOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
    MapsTo γ (Icc 0 1) U

/-- The edge of an achronal set consists of points of its closure which every open neighborhood
    allows a timelike segment to bypass, from the local past of the point to its local future. -/
def hawkingPenroseCausalEdge (C : ConeStructure I M) (S : Set M) : Set M :=
  {x | x ∈ closure S ∧ ∀ U : Set M, IsOpen U → x ∈ U →
    ∃ (a b : ℝ) (γ : ℝ → M), a < b ∧ C.IsTimelikeCurveOn γ (Icc a b) ∧
      hawkingPenroseChronoIn C U (γ a) x ∧ hawkingPenroseChronoIn C U x (γ b) ∧
      MapsTo γ (Icc a b) (U \ S)}

/-- A closed achronal set with empty edge equals its future horismos. -/
theorem hawking_penrose_horismosFuture_eq_of_achronal_edgeless
    {C : ConeStructure I M} (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalPast : ∀ x, x ∈ closure (C.chronoPast {x}))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsClosed S) (hAchronal : C.IsAchronal S)
    (hEdgeless : hawkingPenroseCausalEdge C S = ∅) :
    C.horismosFuture S = S := by
  sorry

end Coelestis.GeneralRelativity
