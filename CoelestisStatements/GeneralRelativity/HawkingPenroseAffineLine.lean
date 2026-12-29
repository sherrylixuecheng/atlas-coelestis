import CoelestisStatements.GeneralRelativity.HawkingPenroseReturnCurves
import CoelestisStatements.GeneralRelativity.HawkingPenroseChronologyFocusing
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert

/-!
# GR-14 · Affine parametrization of an ambient maximizing causal line

Two fixed events in a convex normal neighborhood give a common affine
normalization of maximizing causal windows. Future causal geodesic
completeness and causality identify these windows with pieces of the
same injective maximal geodesic. Inextendibility at both ends makes
the clock surjective. The affine windows preserve ambient maximization,
and achronal windows specialize the argument to zero proper time.

Combined with first-exit gluing and the intrinsic focusing estimates, this
yields strong causality under chronology, future causal geodesic completeness,
causal Ricci convergence, and transverse curvature genericity. The implication
uses a metrizable sigma-compact manifold and has no global hyperbolicity premise.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold MeasureTheory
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

/-- An ambient maximizing causal curve without endpoints is a complete affine line up to an increasing
    continuous bijection of parameters, under future causal geodesic completeness and causality. -/
theorem hawking_penrose_affine_of_maximizing_causal_line
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ)
    {γ : ℝ → M} (hγ : (cones).IsCausalCurveOn γ univ)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hMax : ∀ a b : ℝ, a ≤ b →
      ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b)) :
    ∃ (v : TangentBundle I M) (clock : ℝ → ℝ),
      v.2 ∈ (cones).cone v.proj ∧ cov.geodesicDomain v = univ ∧
      Continuous clock ∧ StrictMono clock ∧ Function.Surjective clock ∧ clock 0 = 0 ∧
      (∀ t, γ t = cov.maximalGeodesic v (clock t)) ∧
      ∀ s t : ℝ, s ≤ t → let G := cov.maximalGeodesic v
        ENNReal.ofReal (lorentzianLength I G s t) = o.timeSeparation (G s) (G t) := by
  sorry

/-- An achronal causal curve without endpoints is a complete affine geodesic up to an increasing
    continuous bijection of parameters, under future causal geodesic completeness and causality. -/
theorem hawking_penrose_affine_of_achronal_causal_line
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ)
    {γ : ℝ → M} (hγ : (cones).IsCausalCurveOn γ univ)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hAchronal : ∀ s t, ¬ (cones).ChronoLT (γ s) (γ t)) :
    ∃ (v : TangentBundle I M) (clock : ℝ → ℝ),
      v.2 ∈ (cones).cone v.proj ∧ cov.geodesicDomain v = univ ∧
      Continuous clock ∧ StrictMono clock ∧ Function.Surjective clock ∧ clock 0 = 0 ∧
      ∀ t, γ t = cov.maximalGeodesic v (clock t) := by
  sorry

variable [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]

/-- The chronology and curvature assumptions exclude every failure of strong causality. -/
theorem hawking_penrose_strong_causality_of_chronology_complete
    (hcov : cov.IsPseudoLeviCivitaConnection) (hChronology : (cones).IsChronological)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ cov.ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    (cones).IsStronglyCausalOn univ := by
  sorry

end Coelestis.GeneralRelativity
