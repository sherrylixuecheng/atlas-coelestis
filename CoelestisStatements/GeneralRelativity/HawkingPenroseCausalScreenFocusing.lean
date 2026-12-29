import CoelestisStatements.GeneralRelativity.HawkingPenroseAffineBottleneck
import CoelestisStatements.GeneralRelativity.HawkingPenroseRegularNullWindows
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ScreenCurvature

/-!
# GR-14 · Intrinsic focusing of complete timelike and null geodesics

For a nonzero causal velocity `k`, the transverse quotient
`kᗮ / (kᗮ ∩ ℝ k)` has a negative-definite metric. It is the full
orthogonal hyperplane in the timelike case, of dimension `n - 1`;
in the null case it has dimension `n - 2`. Parallel transport extends
one negative-orthonormal frame along the affine geodesic.

The trace of the tidal matrix in this frame is the null or timelike
Ricci contraction. A nonzero induced transverse curvature operator
somewhere supplies the strict genericity premise. The same regular
negative-index variations yield an actual fixed-endpoint proper-time
deficit in both causal types.

A further theorem combines this obstruction with compact centered
Avez–Seifert extraction in the globally hyperbolic, boundaryless setting.
The extraction selects a local tangent bundle trivialization from a
convergent subsequence of bottleneck crossings. The relation between the transverse curvature assumption
and the original tensor formulation of genericity, and the construction
of a bottleneck under the general Hawking–Penrose hypotheses, are separate.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set Module Submodule Matrix
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

/-- A nonzero timelike velocity removes one transverse dimension and
a nonzero null velocity removes two. -/
theorem hawking_penrose_screen_dimension {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : V} (hk : IsCausal k) :
    finrank ℝ (NullScreen k) =
      if pseudoInner ℝ k k = 0 then finrank ℝ V - 2 else finrank ℝ V - 1 := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Nonnegative Ricci curvature and nonzero transverse curvature obstruct
maximality on sufficiently long windows of any complete future causal
geodesic, including a timelike geodesic. -/
theorem hawking_penrose_eventually_strict_loss_of_intrinsic_causal_curvature
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : ℝ → M) (hg : cov.IsGeodesicOn γ univ) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (hFuture : ∀ t, (velocity I γ t).2 ∈ o.coneStructure.cone (γ t))
    (hRicci : ∀ t, 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∃ t, screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0)
    (lo hi : ℕ → ℝ) (hLo : Tendsto lo atTop atBot) (hHi : Tendsto hi atTop atTop) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (lorentzianLength I (fun t : ℝ ↦ γ (lo j + t)) 0 (hi j - lo j)) <
        o.timeSeparation (γ (lo j)) (γ (hi j)) := by
  sorry

/-- Intrinsic causal focusing excludes a complete affine geodesic that realizes ambient
    time separation on every symmetric integer window. -/
theorem hawking_penrose_no_symmetric_maximizing_windows_under_focusing
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection) (γ : ℝ → M)
    (hLine : cov.IsGeodesicOn γ univ)
    (hFuture : ∀ t, (velocity I γ t).2 ∈ o.coneStructure.cone (γ t))
    (hRicci : ∀ t, 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∃ t, screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0)
    (hMax : ∀ n : ℕ, ENNReal.ofReal (lorentzianLength I γ (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
      o.timeSeparation (γ (-(n + 1 : ℝ))) (γ (n + 1 : ℝ))) : False := by
  sorry

/-- A chart-local compact bottleneck in a globally hyperbolic spacetime
forces an incomplete causal initial datum if each complete candidate from
the bottleneck has nonnegative Ricci curvature and nontrivial transverse
curvature somewhere along it. -/
theorem hawking_penrose_incomplete_in_globally_hyperbolic_bottleneck
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hRicci : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ →
      ∀ t, let γ := cov.maximalGeodesic v
           0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v ≠ univ := by
  sorry

/-- A compact bottleneck in a globally hyperbolic spacetime has an incomplete
causal initial datum if each complete future causal candidate through it has
nonnegative Ricci curvature and nontrivial transverse curvature somewhere. -/
theorem hawking_penrose_incomplete_over_compact_bottleneck
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hRicci : ∀ v : TangentBundle I M, v.proj ∈ K → v.2 ∈ o.coneStructure.cone v.proj →
      cov.geodesicDomain v = univ →
      ∀ t, let γ := cov.maximalGeodesic v
           0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∀ v : TangentBundle I M, v.proj ∈ K → v.2 ∈ o.coneStructure.cone v.proj →
      cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.proj ∈ K ∧ v.2 ∈ o.coneStructure.cone v.proj ∧
      cov.geodesicDomain v ≠ univ := by
  sorry

end Coelestis.GeneralRelativity
