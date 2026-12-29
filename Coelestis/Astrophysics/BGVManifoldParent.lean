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
  let D := (Dg).geodesicDomain v
  let c := (Dg).maximalGeodesic v
  let V (t : ℝ) : TangentSpace I (c t) := (velocityWithin I c D t).2
  let γ (t : ℝ) : ℝ := pseudoInner ℝ (U t) (V t)
  let A (t : ℝ) : ℝ := pseudoInner ℝ ((Dg).covDerivWithin c D U t) (V t)
  let κ : ℝ := pseudoInner ℝ v.2 v.2
  change κ = 0 ∨ (κ = 1 ∧ ∀ t ∈ D, t ≤ 0 → U t ≠ V t) at hNorm
  have hZero : (0 : ℝ) ∈ D := (Dg).zero_mem_geodesicDomain v
  have hDomain := (Dg).ordConnected_geodesicDomain v
  have hOpen := (Dg).isOpen_geodesicDomain v
  obtain ⟨a, ha, _, haNeg, _, _⟩ := hAverage 0 hZero le_rfl
  have hNontrivial : D.Nontrivial := ⟨a, ha, 0, hZero, haNeg.ne⟩
  obtain ⟨hGeodesic, hInitial⟩ := (Dg).isGeodesicOn_maximalGeodesic v hNontrivial
  have hParallel : (Dg).IsParallelOn c D V := hGeodesic.isParallelOn_velocityWithin
  have hMetric := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    I (M := M)).isPseudoMetricCompatible
  have hInitiallyFuture : V 0 ∈ o.coneStructure.cone (c 0) :=
    (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ o.coneStructure.cone w.proj) hInitial).mpr hFuture
  let _ : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
  have hVelocityFuture (t : ℝ) (ht : t ∈ D) : V t ∈ o.coneStructure.cone (c t) :=
    hParallel.mem_cone hMetric hDomain (hGeodesic.contMDiffOn_one (hDomain.uniqueDiffOn hNontrivial))
      hZero ht hInitiallyFuture
  have hVelocityNorm (t : ℝ) (ht : t ∈ D) : pseudoInner ℝ (V t) (V t) = κ := by
    have h := hGeodesic.pseudoInner_velocityWithin_eq hMetric hParallel hDomain hZero ht
    exact h.trans (congrArg (fun w : TangentBundle I M ↦ pseudoInner ℝ w.2 w.2) hInitial)
  have hPos (t : ℝ) (ht : t ∈ D) (hPast : t ≤ 0) : 0 < γ t := by
    have h := ((o.mem_coneStructure_cone_iff (hObserver t ht hPast).1).mp
      (hVelocityFuture t ht)).2
    simpa only [γ, real_pseudoInner_comm (U t) (V t)] using h
  have hTimelike (hUnit : κ = 1)
      (hDistinct : ∀ t ∈ D, t ≤ 0 → U t ≠ V t) (t : ℝ) (ht : t ∈ D) (hPast : t ≤ 0) :
      1 < γ t := by
    obtain ⟨hUFuture, hUUnit⟩ := hObserver t ht hPast
    have hVUnit := (hVelocityNorm t ht).trans hUnit
    have hUTime := o.isTimelike_of_mem_timecone hUFuture
    have hSquare := inner_self_mul_inner_self_le (coindex_eq_one (c t)) hUTime (V t)
    rw [hUUnit, hVUnit, one_mul] at hSquare
    change 1 ≤ γ t ^ 2 at hSquare
    by_contra! hLe
    have hOne : γ t = 1 := by
      nlinarith [mul_nonneg (hPos t ht hPast).le (sub_nonneg.mpr hLe)]
    have hOrth : pseudoInner ℝ (U t) (V t - U t) = 0 := by
      rw [pseudoInner_sub_right, hUUnit]
      exact sub_eq_zero.mpr hOne
    have hNeg := inner_self_neg_of_inner_eq_zero (coindex_eq_one (c t)) hUTime hOrth
      (sub_ne_zero.mpr (hDistinct t ht hPast).symm)
    have hPair : pseudoInner ℝ (U t) (V t) = 1 := hOne
    rw [pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right,
      real_pseudoInner_comm (U t) (V t), hVUnit, hUUnit, hPair] at hNeg
    linarith
  have hDeriv (t : ℝ) (ht : t ∈ D) (hPast : t ≤ 0) : HasDerivAt γ (A t) t := by
    have hNhds := hOpen.mem_nhds ht
    have hUDiff := hObserverDiff t ht hPast
    have hVDiff := hParallel.1 t ht
    have hDiff : DifferentiableWithinAt ℝ γ D t :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp (hUDiff.pseudoInner_bundle hVDiff)
    have hProduct := hMetric.derivWithin_inner_covDerivWithin
      (hDomain.uniqueDiffOn hNontrivial t ht) hUDiff hVDiff
    have hZeroAcceleration : (Dg).covDerivWithin c D V t = 0 := hParallel.2 t ht
    change derivWithin γ D t = A t + pseudoInner ℝ (U t) ((Dg).covDerivWithin c D V t) at hProduct
    rw [hZeroAcceleration, pseudoInner_zero_right, add_zero, derivWithin_of_mem_nhds hNhds] at hProduct
    rw [← hProduct]
    exact (hDiff.differentiableAt hNhds).hasDerivAt
  let S : ℝ := if κ = 0 then 1 / γ 0 else BGV.Ft (γ 0)
  have hS : 0 < S := by
    rcases hNorm with hNull | ⟨hUnit, hDistinct⟩
    · dsimp only [S]
      rw [ite_eq_left hNull]
      exact one_div_pos.mpr (hPos 0 hZero le_rfl)
    · have hNotNull : κ ≠ 0 := by rw [hUnit]; exact one_ne_zero
      dsimp only [S]
      rw [ite_eq_right hNotNull]
      exact BGV.Ft_pos _ (hTimelike hUnit hDistinct 0 hZero le_rfl)
  have hIntegral (i : ℝ) (hi : i ∈ D) (hiNeg : i < 0)
      (hInt : IntervalIntegrable (bgvManifoldExpansion v U) MeasureTheory.volume i 0) :
      (∫ t in i..0, bgvManifoldExpansion v U t) < S := by
    have htD : Icc i 0 ⊆ D := hDomain.out hi hZero
    have hγDeriv : ∀ t ∈ Icc i 0, HasDerivAt γ (A t) t :=
      fun t ht ↦ hDeriv t (htD ht) ht.2
    rcases hNorm with hNull | ⟨hUnit, hDistinct⟩
    · have hExpansion : bgvManifoldExpansion v U = fun t ↦ -A t / γ t ^ 2 := by
        funext t
        change -A t / (γ t ^ 2 - κ) = -A t / γ t ^ 2
        rw [hNull, sub_zero]
      rw [hExpansion] at hInt ⊢
      dsimp only [S]
      rw [ite_eq_left hNull]
      exact (BGV.bgv_null_integral γ A i 0 hiNeg.le hγDeriv
        (fun t ht ↦ hPos t (htD ht) ht.2) hInt).2
    · have hExpansion : bgvManifoldExpansion v U = fun t ↦ -A t / (γ t ^ 2 - 1) := by
        funext t
        change -A t / (γ t ^ 2 - κ) = -A t / (γ t ^ 2 - 1)
        rw [hUnit]
      have hNotNull : κ ≠ 0 := by rw [hUnit]; exact one_ne_zero
      rw [hExpansion] at hInt ⊢
      dsimp only [S]
      rw [ite_eq_right hNotNull]
      exact (BGV.bgv_timelike_integral γ A i 0 hiNeg.le hγDeriv
        (fun t ht ↦ hTimelike hUnit hDistinct t (htD ht) ht.2) hInt).2
  refine ⟨-S / H₀, ?_⟩
  intro T hT
  by_cases hPast : T ≤ 0
  · obtain ⟨i, hi, hiT, hiNeg, hInt, hAvg⟩ := hAverage T hT hPast
    have hDuration := hAvg.trans_lt (hIntegral i hi hiNeg hInt)
    have hBound : -S / H₀ < i := by
      rw [div_lt_iff₀ hH₀]
      nlinarith only [hDuration]
    exact hBound.le.trans hiT
  · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hS.le) hH₀.le).trans
      (le_of_lt (lt_of_not_ge hPast))

end Coelestis.Astrophysics
