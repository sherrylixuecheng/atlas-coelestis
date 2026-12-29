import CoelestisStatements.GeneralRelativity.HawkingPenroseHorizonNoncompact
import CoelestisStatements.GeneralRelativity.HawkingPenroseAffineLine
import CoelestisStatements.GeneralRelativity.HawkingPenroseConstrainedWindowAssembly
import CoelestisStatements.GeneralRelativity.HawkingPenroseGenericTensor
import CoelestisStatements.GeneralRelativity.HawkingPenroseEdgeless
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose

/-!
# GR-14 · Causal disconnection by the compact future horismos

The horizon and orbit results give a maximal timelike orbit through the
compact horismos whose future lies in the timelike development. An event
on its positive half is timelike before a later development event and is
in the chronological future of the source, so it belongs to the causal
development. Reparametrize both halves and glue them at the source event
to obtain a bi-inextendible timelike curve. The future development
crossing theorem now supplies escaping endpoints and mandatory crossings
for their joining causal curves.

The compact exhaustion produces an ambient maximizing causal line.
Affine rigidity and intrinsic focusing then yield the closed future
trapped surface branch under chronology. The same compact horismos
argument applies to a compact achronal edgeless set. The argument works in the original cones on
a metrizable sigma-compact spacetime.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

section ConeVersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  {C : ConeStructure I M}

/-- Under strong causality the compact horismos of a compact source disconnects escaping
    endpoints in the causal sense used in the Hawking–Penrose argument. -/
theorem hawking_penrose_causal_disconnection_of_compact_horismos
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hLocalPast : ∀ x, (C.chronoPast {x}).Nonempty)
    {S : Set M} (hS : IsCompact S) (hSNonempty : S.Nonempty)
    (hE : IsCompact (C.horismosFuture S)) :
    ∃ p q : ℕ → M, (∀ n, C.ChronoLT (p n) (q n)) ∧
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
      ∀ (n : ℕ) (δ : ℝ → M), C.IsCausalCurveOn δ (Icc 0 1) →
        δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ C.horismosFuture S := by
  sorry

end ConeVersion

open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative

section Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- In a chronological causally geodesically complete Lorentzian manifold under convergence
    and intrinsic transverse genericity, a closed future trapped surface gives a compact
    horismos that every causal curve between the constructed escaping endpoint pairs crosses. -/
theorem hawking_penrose_causal_disconnection_of_closed_future_trapped_surface
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hChronology : (cones).IsChronological)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    IsCompact ((cones).horismosFuture (range ι)) ∧
      ∃ p q : ℕ → M, (∀ n, (cones).ChronoLT (p n) (q n)) ∧
        (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
        ∀ (n : ℕ) (δ : ℝ → M), (cones).IsCausalCurveOn δ (Icc 0 1) →
          δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ (cones).horismosFuture (range ι) := by
  sorry

/-- A compact nonempty source with compact future horismos forces causal geodesic
    incompleteness under chronology, convergence and intrinsic genericity. -/
theorem hawking_penrose_incomplete_of_compact_future_horismos
    {S : Set M} (hS : IsCompact S) (hNonempty : S.Nonempty)
    (hHorismos : (∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ) → IsCompact ((cones).horismosFuture S))
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

/-- The compact achronal edgeless-set alternative of Hawking–Penrose. -/
theorem hawking_penrose_incomplete_of_compact_achronal_edgeless
    {S : Set M} (hS : IsCompact S) (hNonempty : S.Nonempty)
    (hAchronal : (cones).IsAchronal S) (hEdgeless : hawkingPenroseCausalEdge cones S = ∅)
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

/-- The closed future trapped surface branch of Hawking–Penrose yields
    an incomplete causal geodesic under chronology, Ricci convergence
    and intrinsic transverse genericity. -/
theorem hawking_penrose_incomplete_of_closed_future_trapped_surface
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

/-- The chronological trapped-surface branch with genericity expressed as the
    classical twice-antisymmetrized curvature tensor. -/
theorem hawking_penrose_incomplete_of_closed_future_trapped_surface_classical_generic
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

end Lorentzian

end Coelestis.GeneralRelativity
