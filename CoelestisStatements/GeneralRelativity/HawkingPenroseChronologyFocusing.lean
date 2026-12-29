import CoelestisStatements.GeneralRelativity.HawkingPenroseCausalScreenFocusing
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain

/-!
# GR-14 · Causal focusing rules out closed causal curves under chronology

In a chronological spacetime a closed causal curve maximizes with zero
proper time. The vendored rigidity and corner theorems reparametrize it
as a geodesic and identify positively proportional velocities across
one return. If its affine extension is complete, geodesic uniqueness
propagates the return to an affine symmetry on the whole parameter line.
A nontrivial scale would give a fixed parameter at which the nonzero
velocity is equal to a different multiple of itself. The geodesic is
therefore periodic with its original affine period.

A future timelike relation between any two points of that periodic
future causal geodesic would push up to a closed timelike curve. But
causal convergence and a nonzero transverse curvature somewhere give
positive time separation on sufficiently long windows. Hence chronology,
causal completeness, and the two curvature conditions imply causality.

Global hyperbolicity is not used. This rules out closed causal curves.
Strong causality and escape of inextendible curves without periodicity
require a different limit-curve argument.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "cones" => TimeOrientation.coneStructure o

/-- In a chronological, causally complete spacetime, a closed causal curve
gives a periodic affinely parametrized future causal geodesic. -/
theorem hawking_penrose_periodic_geodesic_of_closed_causal_curve
    (hcov : cov.IsPseudoLeviCivitaConnection) (hChronology : (cones).IsChronological)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj → cov.geodesicDomain v = univ)
    {p : M} (hLoop : (cones).CausalPrec p p) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ cov.geodesicDomain v = univ ∧
      cov.IsGeodesicOn (cov.maximalGeodesic v) univ ∧
      (∀ t, (velocity I (cov.maximalGeodesic v) t).2 ∈
        (cones).cone (cov.maximalGeodesic v t)) ∧
      (cones).IsCausalCurveOn (cov.maximalGeodesic v) univ ∧
      Function.Periodic (cov.maximalGeodesic v) 1 := by
  sorry

/-- Causal completeness, causal convergence and transverse curvature
genericity upgrade chronology to causality without global hyperbolicity. -/
theorem hawking_penrose_causality_of_chronology_complete
    (hcov : cov.IsPseudoLeviCivitaConnection) (hChronology : (cones).IsChronological)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj → cov.geodesicDomain v = univ)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ cov.ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    (cones).IsCausal := by
  sorry

end Coelestis.GeneralRelativity
