import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# GR-14 · Future development and chronological boundary rays

For a compact source, a point on the boundary of its chronological future
outside its horismos has a past-inextendible causal ray contained in that
same part of the boundary. This uses the two-ended limit theorem and
causal push-up, without assuming closed causal futures.

Future development here means that every past-inextendible causal
half-line ending at the point meets the prescribed set. A causal segment
ending in this development must cross that set if it starts at the
endpoint of a past-inextendible ray avoiding the set. Applied to a
timelike orbit through a compact achronal cut, arbitrarily late visits
to the development give escaping endpoint pairs with mandatory causal
crossings. Existence of such a future orbit is a separate horizon step.

Causal background: Minguzzi, Causality theory for closed cone structures
with applications, arXiv:1709.06494, Lemma 2.7 and Definition 2.31.
Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C : ConeStructure I M}

/-- Future development tested by past-inextendible causal half-lines with endpoint at zero. -/
def hawkingPenroseFutureDevelopment (C : ConeStructure I M) (K : Set M) : Set M :=
  {q | ∀ η : ℝ → M, C.IsCausalCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
    η 0 = q → ∃ t ∈ Iic (0 : ℝ), η t ∈ K}

/-- A causal segment from the end of a past ray avoiding a set to its future development
    crosses the set. -/
theorem hawking_penrose_causal_segment_crosses_development
    {K : Set M} {ρ δ : ℝ → M}
    (hρ : C.IsCausalCurveOn ρ (Iic 0)) (hInext : IsPastInextendibleOn ρ (Iic 0))
    (hAvoid : ∀ t ∈ Iic (0 : ℝ), ρ t ∉ K)
    (hδ : C.IsCausalCurveOn δ (Icc 0 1)) (hJoin : ρ 0 = δ 0)
    (hEnd : δ 1 ∈ hawkingPenroseFutureDevelopment C K) :
    ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K := by
  sorry

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- A past-inextendible causal ray through a chronological boundary point outside the horismos
    remains on the boundary and avoids the horismos. -/
theorem hawking_penrose_past_ray_on_frontier_outside_horismos
    [T2Space M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    {S : Set M} (hS : IsCompact S)
    (hFuture : ∀ x ∈ S, x ∈ closure (C.chronoFuture {x}))
    {q : M} (hFront : q ∈ frontier (C.chronoFuture S)) (hNo : q ∉ C.horismosFuture S) :
    ∃ η : ℝ → M, η 0 = q ∧ C.IsCausalCurveOn η (Iic 0) ∧ IsPastInextendibleOn η (Iic 0) ∧
      MapsTo η (Iic 0) (frontier (C.chronoFuture S) \ C.horismosFuture S) := by
  sorry

/-- Arbitrarily late visits to the future development of an achronal cut
    give escaping endpoint pairs whose joining causal curves cross that cut. -/
theorem hawking_penrose_causal_disconnection_of_development
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    {K : Set M} (hAchronal : C.IsAchronal K)
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ univ) (hZero : γ 0 ∈ K)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hLate : ∀ R : ℝ, ∃ t ≥ R, γ t ∈ hawkingPenroseFutureDevelopment C K) :
    ∃ p q : ℕ → M, (∀ n, C.ChronoLT (p n) (q n)) ∧
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
      ∀ (n : ℕ) (δ : ℝ → M), C.IsCausalCurveOn δ (Icc 0 1) →
        δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K := by
  sorry

/-- Future development tested against past-inextendible timelike half-lines. -/
def hawkingPenroseTimelikeFutureDevelopment (C : ConeStructure I M) (K : Set M) : Set M :=
  {q | ∀ η : ℝ → M, C.IsTimelikeCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
    η 0 = q → ∃ t ∈ Iic (0 : ℝ), η t ∈ K}

/-- The timelike future development of a closed cut is closed under strong causality off the cut.
    A past timelike ray avoiding the cut keeps its avoidance after perturbing its last endpoint. -/
theorem hawking_penrose_isClosed_timelike_development
    {K : Set M} (hK : IsClosed K) (hStrong : C.IsStronglyCausalOn Kᶜ) :
    IsClosed (hawkingPenroseTimelikeFutureDevelopment C K) := by
  sorry

end Coelestis.GeneralRelativity
