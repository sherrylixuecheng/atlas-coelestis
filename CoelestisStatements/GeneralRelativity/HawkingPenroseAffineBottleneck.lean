import CoelestisStatements.GeneralRelativity.HawkingPenroseCompactLevel
import CoelestisStatements.GeneralRelativity.HawkingPenroseWindowLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.MaximizingCorner
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain

/-!
# GR-14 · Actual compact initial data and finite maximizing windows

On a compact bottleneck covered by one tangent-bundle trivialization, use
unit chart norm to fix the affine scale of future causal velocities. The
possible centered velocities form a compact subset of the tangent bundle.
In a boundaryless globally hyperbolic spacetime, Avez–Seifert gives
maximizing geodesics for the endpoint pairs. After centering at a crossing
and changing the affine scale, their initial velocities belong to the
same compact subset, and every contained closed subwindow maximizes.

Under the additional contradiction premise that all normalized data
generate complete geodesics, continuity of the exponential map on its
domain makes the image of every bounded affine window compact. The
escaping endpoints then force maximizing intervals to grow without
bound in both affine directions. Constant affine speed and continuity of
the time separation give a single complete limiting geodesic maximizing
on all symmetric integer windows.

The bottleneck and the escaping endpoint pairs are taken as inputs. A
convergent subsequence of bottleneck crossings supplies a single local
chart for the selected segments, even if the whole bottleneck does not
lie in any one chart. The causal hypotheses of the general
Hawking–Penrose theorem are weaker than global hyperbolicity.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set MeasureTheory PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Future causal vectors with unit norm in a chosen bundle chart,
based in the bottleneck. -/
def hawkingPenroseUnitInitialData (K : Set M) : Set (TangentBundle I M) :=
  {v | v.proj ∈ K ∧ ‖(e v).2‖ = 1 ∧ v.2 ∈ o.coneStructure.cone v.proj}

/-- The initial data are compact over a compact bottleneck covered by
the chosen bundle chart. -/
theorem hawking_penrose_isCompact_unit_initial_data {K : Set M}
    (hK : IsCompact K) (hChart : K ⊆ e.baseSet) :
    IsCompact (hawkingPenroseUnitInitialData o e K) := by
  sorry

/-- Geodesics for escaping pairs can be affinely centered and normalized
at their bottleneck crossings. Every subwindow of each segment maximizes. -/
theorem hawking_penrose_exists_centered_maximizing_segments
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K) :
    ∃ (v : ℕ → TangentBundle I M) (a b : ℕ → ℝ),
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop,
        cov.maximalGeodesic (v n) (a n) ∉ L ∧ cov.maximalGeodesic (v n) (b n) ∉ L) ∧
      ∀ᶠ n in atTop, v n ∈ hawkingPenroseUnitInitialData o e K ∧ a n < 0 ∧ 0 < b n ∧
        Icc (a n) (b n) ⊆ cov.geodesicDomain (v n) ∧
        o.coneStructure.IsCausalCurveOn (cov.maximalGeodesic (v n)) (Icc (a n) (b n)) ∧
        ∀ s t, a n ≤ s → s ≤ t → t ≤ b n →
          ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic (v n)) s t) =
            o.timeSeparation (cov.maximalGeodesic (v n) s) (cov.maximalGeodesic (v n) t) := by
  sorry

/-- If all compact normalized initial data generate complete geodesics,
escaping endpoints of centered segments escape in affine parameter as well. -/
theorem hawking_penrose_affine_endpoints_escape_of_complete
    {K : Set M} (hK : IsCompact K) (hChart : K ⊆ e.baseSet)
    (hComplete : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ)
    (v : ℕ → TangentBundle I M) (a b : ℕ → ℝ)
    (hData : ∀ᶠ n in atTop, v n ∈ hawkingPenroseUnitInitialData o e K ∧ a n ≤ 0 ∧ 0 ≤ b n)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop,
      cov.maximalGeodesic (v n) (a n) ∉ L ∧ cov.maximalGeodesic (v n) (b n) ∉ L) :
    ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, a n < -R ∧ R < b n := by
  sorry

/-- If the chart-normalized data are complete, an actual maximal geodesic
through the bottleneck maximizes between the endpoints of every symmetric
integer window. Both proper-time and separation continuity are derived. -/
theorem hawking_penrose_exists_maximizing_windows_of_complete
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hComplete : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ) :
    ∃ v ∈ hawkingPenroseUnitInitialData o e K,
      cov.IsGeodesicOn (cov.maximalGeodesic v) univ ∧
      (∀ t, (velocity I (cov.maximalGeodesic v) t).2 ∈
        o.coneStructure.cone (cov.maximalGeodesic v t)) ∧
      ∀ n : ℕ,
        ENNReal.ofReal
            (lorentzianLength I (cov.maximalGeodesic v) (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          o.timeSeparation (cov.maximalGeodesic v (-(n + 1 : ℝ)))
            (cov.maximalGeodesic v (n + 1 : ℝ)) := by
  sorry

/-- Compactness of the entire bottleneck selects a subsequence of crossings
inside one local chart. Completeness on causal data over the original
bottleneck gives a maximizing geodesic without a global chart hypothesis. -/
theorem hawking_penrose_exists_maximizing_windows_over_compact_bottleneck
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hComplete : ∀ v : TangentBundle I M, v.proj ∈ K →
      v.2 ∈ o.coneStructure.cone v.proj → cov.geodesicDomain v = univ) :
    ∃ v : TangentBundle I M, v.proj ∈ K ∧ v.2 ∈ o.coneStructure.cone v.proj ∧
      cov.IsGeodesicOn (cov.maximalGeodesic v) univ ∧
      (∀ t, (velocity I (cov.maximalGeodesic v) t).2 ∈
        o.coneStructure.cone (cov.maximalGeodesic v t)) ∧
      ∀ n : ℕ,
        ENNReal.ofReal
            (lorentzianLength I (cov.maximalGeodesic v) (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          o.timeSeparation (cov.maximalGeodesic v (-(n + 1 : ℝ)))
            (cov.maximalGeodesic v (n + 1 : ℝ)) := by
  sorry

end Coelestis.GeneralRelativity
