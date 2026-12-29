import BGV.General
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalDisplacement
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential

/-!
# Borde–Guth–Vilenkin past incompleteness on a Lorentzian manifold (AC-12)

The canonical Levi–Civita connection determines the maximal affine geodesic and its
parameter interval in a time-oriented, Hausdorff, boundaryless C³ Lorentzian manifold
with C² metric. Along its past portion, a differentiable section of the tangent bundle
gives the future unit velocities of the comoving observers. A congruence defined
along the observed geodesic supplies this section. Only its values and
differentiability along that geodesic enter the bound.

In signature `(+,−,…,−)`, with observer velocity `U` and geodesic velocity `V`,
write `γ = g(U,V)` and `κ = g(V,V)` (zero for null, one for unit timelike).
The directional expansion of Borde, Guth and Vilenkin is
`H = -g(∇_V U,V)/(γ²−κ)`. Metric compatibility and parallelism of `V`
differentiate the scalar `γ` intrinsically. The Lorentz cones give `γ > 0` in
the null case and `γ > 1` in the noncomoving timelike case. Integrating the
derivative of slowness bounds the affine duration of all sufficiently expanding
segments and hence bounds the entire maximal affine domain below.

The average hypothesis requires one positive lower bound on intervals running from
past parameters cofinal towards the past endpoint to the reference parameter zero.
The expansion is assumed interval-integrable on those finite intervals. No
curvature condition or gravitational field equation is used.

See Borde, Guth and Vilenkin, arXiv:gr-qc/0110012, Sec. III, Eqs. (8)–(11).
Manifold geometry: or4nge19/pseudo-riemannian, Apache-2.0,
pin 751b4067a720b412fc74e26d6fbdbc46fa408045.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Bundle Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Coelestis.Astrophysics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]

local notation "Dg" => pseudoLeviCivitaConnection I M

/-- Directional expansion measured along an affine geodesic by the comoving observer
section, in the positive-time signature of the Lorentzian geometry library. -/
noncomputable def bgvManifoldExpansion (v : TangentBundle I M)
    (U : ∀ t : ℝ, TangentSpace I ((Dg).maximalGeodesic v t)) (t : ℝ) : ℝ :=
  let D := (Dg).geodesicDomain v
  let c := (Dg).maximalGeodesic v
  let V := (velocityWithin I c D t).2
  let numerator := -pseudoInner ℝ ((Dg).covDerivWithin c D U t) V
  numerator / (pseudoInner ℝ (U t) V ^ 2 - pseudoInner ℝ v.2 v.2)

/-- A uniform positive lower bound on the average directional expansion towards the past
end of a maximal null or unit timelike geodesic forces its affine domain to be bounded
below. The timelike geodesic is noncomoving along the past portion. -/
theorem bgv_maximal_geodesic_past_incomplete
    (o : TimeOrientation I M) (v : TangentBundle I M)
    (U : ∀ t : ℝ, TangentSpace I ((Dg).maximalGeodesic v t))
    (hFuture : v.2 ∈ o.coneStructure.cone v.proj)
    (hNorm : pseudoInner ℝ v.2 v.2 = 0 ∨
      (pseudoInner ℝ v.2 v.2 = 1 ∧
        ∀ t ∈ (Dg).geodesicDomain v, t ≤ 0 →
          U t ≠ (velocityWithin I ((Dg).maximalGeodesic v) ((Dg).geodesicDomain v) t).2))
    (hObserver : ∀ t ∈ (Dg).geodesicDomain v, t ≤ 0 →
      U t ∈ o.timecone ((Dg).maximalGeodesic v t) ∧ pseudoInner ℝ (U t) (U t) = 1)
    (hObserverDiff : ∀ t ∈ (Dg).geodesicDomain v, t ≤ 0 →
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun s ↦ (⟨(Dg).maximalGeodesic v s, U s⟩ : TangentBundle I M)) ((Dg).geodesicDomain v) t)
    {H₀ : ℝ} (hH₀ : 0 < H₀)
    (hAverage : ∀ T ∈ (Dg).geodesicDomain v, T ≤ 0 →
      ∃ a ∈ (Dg).geodesicDomain v, a ≤ T ∧ a < 0 ∧
        IntervalIntegrable (bgvManifoldExpansion v U) MeasureTheory.volume a 0 ∧
        H₀ * (0 - a) ≤ ∫ t in a..0, bgvManifoldExpansion v U t) :
    BddBelow ((Dg).geodesicDomain v) := by
  sorry

end Coelestis.Astrophysics
