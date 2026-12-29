import CoelestisStatements.GeneralRelativity.HawkingPenroseHorismosBottleneck
import CoelestisStatements.GeneralRelativity.HawkingPenroseCausalScreenFocusing
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose

/-!
# GR-14 · A trapped horismos gives actual Avez–Seifert windows

A bi-inextendible timelike curve through a point of a compact source
supplies the endpoint pairs. Global hyperbolicity in the reversed time
orientation makes its past leave the causal future of the source.
Its future already lies in the chronological future. Both ends escape
every compact set. The closed causal future and open chronological
future therefore force every joining path to meet the actual horismos.

For a closed future trapped immersion, the vendored null-normal comparison
makes the horismos compact if the normalized normals reach affine time one.
Assuming complete causal geodesics supplies this condition. The compact
horismos then gives the bottleneck for the intrinsic causal focusing
argument. The conclusion does not require a noncompact Cauchy surface.

The ambient setting is boundaryless, metrizable and globally hyperbolic.
A convergent subsequence of crossings chooses a local tangent chart,
so the entire horismos need not lie in one trivialization. Curvature
genericity is a nonzero intrinsic transverse tidal operator along each
complete future causal geodesic.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold TopologicalSpace
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [TopologicalSpace.MetrizableSpace M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "cones" => TimeOrientation.coneStructure o

/-- In globally hyperbolic Lorentzian geometry, the compact future
horismos of a nonempty compact source gives a bottleneck for the
actual chronological relation. -/
theorem hawking_penrose_actual_horismos_bottleneck
    (hGH : (cones).IsGloballyHyperbolic)
    {A : Set M} (hA : IsCompact A) (hNonempty : A.Nonempty)
    (hHorismos : IsCompact ((cones).horismosFuture A)) :
    CompactTimeBottleneck (cones).ChronoLT ((cones).horismosFuture A) := by
  sorry

local notation "Dg" => pseudoLeviCivitaConnection I M

/-- A closed future trapped surface forces causal geodesic incompleteness
in a globally hyperbolic spacetime under causal convergence and intrinsic
transverse genericity. The tangent chart is chosen along a subsequence. -/
theorem hawking_penrose_incomplete_of_trapped_surface_globally_hyperbolic
    (hGH : (cones).IsGloballyHyperbolic)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

/-- A closed future trapped surface yields causal geodesic incompleteness
in the globally hyperbolic, chart-local setting, under causal convergence
and intrinsic transverse genericity. -/
theorem hawking_penrose_incomplete_of_charted_trapped_horismos
    (hGH : (cones).IsGloballyHyperbolic)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (hChart : (cones).horismosFuture (range ι) ⊆ e.baseSet)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

end Coelestis.GeneralRelativity
