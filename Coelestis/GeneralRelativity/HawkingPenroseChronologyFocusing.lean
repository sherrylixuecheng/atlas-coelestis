import Coelestis.GeneralRelativity.HawkingPenroseCausalScreenFocusing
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

private theorem periodic_of_affine_return
    {γ : ℝ → M} (hLine : cov.IsGeodesicOn γ univ)
    (hFuture : ∀ t, (velocity I γ t).2 ∈ (cones).cone (γ t))
    {r : ℝ} (hr : 0 < r)
    (hReturn : velocity I γ 0 = ⟨γ 1, r • (velocity I γ 1).2⟩) :
    Function.Periodic γ 1 := by
  let k := r⁻¹
  let f (t : ℝ) := γ (1 * t + 1)
  let g (t : ℝ) := γ (k * t + 0)
  have hkMul : k * r = 1 := inv_mul_cancel₀ hr.ne'
  have hGeoF : cov.IsGeodesicOn f univ := by
    simpa only [f, preimage_univ] using hLine.comp_mul_add 1 1
  have hGeoG : cov.IsGeodesicOn g univ := by
    simpa only [g, preimage_univ] using hLine.comp_mul_add k 0
  have hVelF (t : ℝ) : velocityWithin I f univ t = velocity I γ (1 * t + 1) := by
    have ht : t ∈ (fun u : ℝ ↦ 1 * u + 1) ⁻¹' (univ : Set ℝ) := mem_univ _
    have h := hLine.velocityWithin_comp_mul_add 1 1 ht
    have hV := congrFun (velocityWithin_univ (I := I) γ) (1 * t + 1)
    calc
      _ = ⟨γ (1 * t + 1), (1 : ℝ) • (velocityWithin I γ univ (1 * t + 1)).2⟩ := by
        simpa only [f, preimage_univ] using h
      _ = _ := by
        have hs : (velocityWithin I γ univ (1 * t + 1)).2 =
            (velocity I γ (1 * t + 1)).2 := TotalSpace.mk_inj.mp hV
        exact congrArg (fun u : TangentSpace I (γ (1 * t + 1)) ↦
          (⟨γ (1 * t + 1), u⟩ : TangentBundle I M)) ((one_smul ℝ _).trans hs)
  have hVelG (t : ℝ) : velocityWithin I g univ t =
      ⟨γ (k * t + 0), k • (velocity I γ (k * t + 0)).2⟩ := by
    have ht : t ∈ (fun u : ℝ ↦ k * u + 0) ⁻¹' (univ : Set ℝ) := mem_univ _
    have h := hLine.velocityWithin_comp_mul_add k 0 ht
    have hs : (velocityWithin I γ univ (k * t + 0)).2 = (velocity I γ (k * t + 0)).2 :=
      TotalSpace.mk_inj.mp (congrFun (velocityWithin_univ (I := I) γ) (k * t + 0))
    calc
      _ = ⟨γ (k * t + 0), k • (velocityWithin I γ univ (k * t + 0)).2⟩ := by
        simpa only [g, preimage_univ] using h
      _ = _ := congrArg (fun u ↦ (⟨γ (k * t + 0), k • u⟩ : TangentBundle I M)) hs
  have hInitial : velocityWithin I f univ 0 = velocityWithin I g univ 0 := by
    rw [hVelF, hVelG, show (1 : ℝ) * 0 + 1 = 1 by ring, show k * 0 + 0 = 0 by ring]
    have hScale := congrArg (fun w : TangentBundle I M ↦
      (⟨w.proj, k • w.2⟩ : TangentBundle I M)) hReturn
    calc
      velocity I γ 1 = ⟨γ 1, k • (r • (velocity I γ 1).2)⟩ := by
        rw [smul_smul, hkMul, one_smul]
        rfl
      _ = ⟨γ 0, k • (velocity I γ 0).2⟩ := hScale.symm
  have hSame := hGeoF.eqOn_velocityWithin hGeoG isPreconnected_univ (mem_univ 0) hInitial
  have hk : k = 1 := by
    by_contra h
    let t : ℝ := 1 / (k - 1)
    have hMultiply : t * (k - 1) = 1 := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    have hFix : 1 * t + 1 = k * t + 0 := by nlinarith only [hMultiply]
    have hEqual := hSame (mem_univ t)
    rw [hVelF t, hVelG t, hFix] at hEqual
    let w := (velocity I γ (k * t + 0)).2
    have hw : w ≠ 0 := by
      intro he
      have hv : w ∈ (cones).cone (γ (k * t + 0)) := hFuture (k * t + 0)
      rw [he] at hv
      exact (cones).blunt _ hv
    have hVec : w = k • w := TotalSpace.mk_inj.mp hEqual
    have hScalars : (1 : ℝ) = k := smul_left_injective ℝ hw ((one_smul ℝ w).trans hVec)
    exact h hScalars.symm
  intro t
  have hValue := congrArg TotalSpace.proj (hSame (mem_univ t))
  change γ (1 * t + 1) = γ (k * t + 0) at hValue
  simpa only [hk, one_mul, add_zero] using hValue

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
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hPlain := o.isCausallyPlain_coneStructure
  have hZero : o.timeSeparation p p = 0 := by
    apply le_antisymm _ bot_le
    exact not_lt.mp fun h ↦ hChronology p ((o.timeSeparation_pos_iff hPlain).mp h)
  obtain ⟨c, hCausal, hStart, hEnd⟩ := hLoop
  have hMax : ENNReal.ofReal (lorentzianLength I c 0 1) = o.timeSeparation (c 0) (c 1) := by
    apply le_antisymm (o.lorentzianLength_le_timeSeparation zero_le_one hCausal)
    rw [hStart, hEnd, hZero]
    exact bot_le
  obtain ⟨δ, σ, hδGeo, hδCausal, hTrack, hδMax⟩ :=
    hcov.exists_isGeodesicOn_reparam zero_lt_one hCausal
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hMax
  have hδStart : δ 0 = p := by
    have h := hTrack ⊥
    rw [σ.map_bot] at h
    exact h.symm.trans hStart
  have hδEnd : δ 1 = p := by
    have h := hTrack ⊤
    rw [σ.map_top] at h
    exact h.symm.trans hEnd
  have hδLength : lorentzianLength I δ 0 1 = 0 := by
    rw [hStart, hEnd, hZero] at hδMax
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hδMax) (lorentzianLength_nonneg _ zero_le_one)
  have hδDouble : ENNReal.ofReal (lorentzianLength I δ 0 1 + lorentzianLength I δ 0 1) =
      o.timeSeparation (δ 0) (δ 1) := by
    rw [hδLength, hδStart, hδEnd, hZero, zero_add, ENNReal.ofReal_zero]
  obtain ⟨r, hr, hCorner⟩ := hcov.exists_pos_smul_of_add_eq_timeSeparation
    hδGeo hδGeo hδCausal hδCausal (hδEnd.trans hδStart.symm)
    BoundarylessManifold.isInteriorPoint hδDouble
  let v := velocityWithin I δ (Icc 0 1) 0
  have hStartMem := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hEndMem := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hv : v.2 ∈ (cones).cone v.proj :=
    hδGeo.velocityWithin_mem_cone hcov.isPseudoMetricCompatible hδCausal zero_lt_one hStartMem
  have hDomain := hComplete v hv
  have hNontriv : (cov.geodesicDomain v).Nontrivial := by
    rw [hDomain]
    exact ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩
  let γ := cov.maximalGeodesic v
  obtain ⟨hLine, hInitial⟩ := cov.isGeodesicOn_maximalGeodesic v hNontriv
  rw [hDomain] at hLine hInitial
  have hAgree : EqOn δ γ (Icc 0 1) :=
    hδGeo.eqOn_maximalGeodesic isPreconnected_Icc hStartMem
  have hVelocityEnd : velocityWithin I δ (Icc 0 1) 1 = velocity I γ 1 := by
    calc
      _ = velocityWithin I γ (Icc 0 1) 1 := velocityWithin_congr_of_mem (fun _ ht ↦ hAgree ht) hEndMem
      _ = velocityWithin I γ univ 1 := velocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc zero_lt_one 1 hEndMem) (hLine.mdifferentiableWithinAt (mem_univ 1))
      _ = _ := congrFun (velocityWithin_univ (I := I) γ) 1
  have hReturn : velocity I γ 0 = ⟨γ 1, r • (velocity I γ 1).2⟩ := by
    have hInitialVelocity : velocity I γ 0 = v := by
      simpa only [velocityWithin_univ] using hInitial
    exact hInitialVelocity.trans ((show v = ⟨δ 1, r • (velocityWithin I δ (Icc 0 1) 1).2⟩ from hCorner).trans
      (congrArg (fun w : TangentBundle I M ↦ (⟨w.proj, r • w.2⟩ : TangentBundle I M)) hVelocityEnd))
  have hAtZero : (velocityWithin I γ univ 0).2 ∈ (cones).cone (γ 0) :=
    (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) hInitial).mpr hv
  have hFuture (t : ℝ) : (velocity I γ t).2 ∈ (cones).cone (γ t) := by
    have he := hLine.isParallelOn_velocityWithin.mem_cone
      hcov.isPseudoMetricCompatible ordConnected_univ (hLine.contMDiffOn_one uniqueDiffOn_univ)
      (mem_univ 0) (mem_univ t) hAtZero
    change (velocityWithin I γ univ t).2 ∈ (cones).cone (γ t) at he
    have h := congrFun (velocityWithin_univ (I := I) γ) t
    exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) h).mp he
  have hCausalLine := hcov.isPseudoMetricCompatible.isCausalCurveOn_maximalGeodesic hv
  rw [hDomain] at hCausalLine
  exact ⟨v, hv, hDomain, hLine, hFuture, hCausalLine, periodic_of_affine_return o hLine hFuture hr hReturn⟩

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
  intro p hLoop
  obtain ⟨v, hv, hDomain, hLine, hFuture, hCausal, hPeriodic⟩ :=
    hawking_penrose_periodic_geodesic_of_closed_causal_curve o hcov hChronology hComplete hLoop
  let γ := cov.maximalGeodesic v
  have hRicciAlong (t : ℝ) : 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2 := by
    obtain ⟨_, -, ht⟩ := o.mem_coneStructure_cone.mp (hFuture t)
    exact hRicci _ _ ht.1
  let hi (n : ℕ) : ℝ := n + 1
  let lo (n : ℕ) : ℝ := -hi n
  have hHi : Tendsto hi atTop atTop := by
    have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [tendsto_atTop.1 hNat b] with n hn
    dsimp only [hi]
    linarith
  have hLo : Tendsto lo atTop atBot := tendsto_neg_atTop_atBot.comp hHi
  obtain ⟨n, hStrict⟩ := (hawking_penrose_eventually_strict_loss_of_intrinsic_causal_curvature hcov γ
    hLine (fun _ ↦ BoundarylessManifold.isInteriorPoint) hFuture hRicciAlong
    (hGeneric v hv hDomain) lo hi hLo hHi).exists
  have hChrono : (cones).ChronoLT (γ (lo n)) (γ (hi n)) :=
    (o.timeSeparation_pos_iff o.isCausallyPlain_coneStructure).mp (bot_le.trans_lt hStrict)
  obtain ⟨m, hm⟩ := exists_nat_ge (hi n - lo n)
  have hTime : hi n ≤ lo n + (m : ℝ) := by linarith
  have hBack := hCausal.causalLE_of_le (mem_univ (hi n)) (mem_univ (lo n + (m : ℝ))) hTime
  have hReturn : γ (lo n + (m : ℝ)) = γ (lo n) := by
    simpa only [mul_one] using (hPeriodic.nat_mul m) (lo n)
  change (cones).CausalLE (γ (hi n)) (γ (lo n + (m : ℝ))) at hBack
  rw [hReturn] at hBack
  exact hChronology _ (ConeStructure.ChronoLT.trans_causalLE o.isCausallyPlain_coneStructure hChrono hBack)

end Coelestis.GeneralRelativity
