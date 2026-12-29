import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalDisplacement
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain

/-!
# GR-14 · Splitting causal returns at a first exit

In a causal Lorentzian manifold, failure of strong causality at a point
gives a limiting causal prefix from the point to a distinct first-exit
limit. The two-ended limit theorem on the suffixes gives a past-inextendible
curve ending at the point and a future-inextendible curve starting at the
exit limit. Closure of the reversed causal relation across the two rays
excludes any timelike shortcut from one ray to the other.

Gluing the prefix and the rays gives an achronal bi-inextendible
causal curve through the point. Global affine geodesic reparametrization
and the curvature obstruction are separate steps. No global hyperbolicity
hypothesis is used.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace Coelestis.GeneralRelativity

/-- A continuous return exiting a closed neighborhood has a first boundary point. -/
theorem return_curve_first_exit
    {X : Type*} [TopologicalSpace X] {K : Set X} {γ : ℝ → X}
    (hK : IsClosed K) (hγ : ContinuousOn γ (Icc 0 1))
    (hStart : γ 0 ∈ interior K) (hEnd : γ 1 ∈ interior K)
    (hExit : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K \ interior K ∧ MapsTo γ (Icc 0 t) K := by
  let exits := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (interior K)ᶜ
  have hClosed : IsClosed exits :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
  have hCompact : IsCompact exits :=
    isCompact_Icc.of_isClosed_subset hClosed inter_subset_left
  have hNonempty : exits.Nonempty := by
    obtain ⟨t, ht, hOut⟩ := hExit
    exact ⟨t, ht, fun hin ↦ hOut (interior_subset hin)⟩
  obtain ⟨ht, hLeast⟩ := hCompact.isLeast_sInf hNonempty
  let t := sInf exits
  have hNotInterior : γ t ∉ interior K := ht.2
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1.1 fun h ↦ hNotInterior (by rwa [← h])
  have ht₁ : t < 1 := lt_of_le_of_ne ht.1.2 fun h ↦ hNotInterior (by rwa [h])
  have hBefore {s : ℝ} (hs : 0 ≤ s) (hst : s < t) : γ s ∈ interior K := by
    by_contra hOut
    exact (not_le_of_gt hst) (hLeast ⟨⟨hs, hst.le.trans ht.1.2⟩, hOut⟩)
  have hLeft : Tendsto γ (𝓝[<] t) (𝓝 (γ t)) :=
    (hγ t ht.1).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht₀ ht₁)))
  have hBoundary : γ t ∈ K := hK.mem_of_tendsto hLeft (by
    filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs
    exact interior_subset (hBefore hs.1.le hs.2))
  refine ⟨t, ⟨ht₀, ht₁⟩, ⟨hBoundary, ht.2⟩, ?_⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hst
  · exact hBoundary
  · exact interior_subset (hBefore hs.1 hst)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "cones" => TimeOrientation.coneStructure o

/-- Failure of strong causality in the causal case gives two ordered inextendible rays
    joined by a finite causal connector, with no chronological shortcut between them. -/
theorem hawking_penrose_return_rays
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    {p : M} (hFail : ¬ (cones).IsStronglyCausalAt p) :
    ∃ q, p ≠ q ∧ (cones).CausalPrec p q ∧
      ∃ (past : C(Iic (0 : ℝ), M)) (future : C(Ici (0 : ℝ), M)),
        past ⟨0, self_mem_Iic⟩ = p ∧ future ⟨0, self_mem_Ici⟩ = q ∧
        (cones).IsCausalCurveOn (IicExtend past) (Iic 0) ∧
        IsPastInextendibleOn (IicExtend past) (Iic 0) ∧
        (cones).IsCausalCurveOn (IciExtend future) (Ici 0) ∧
        IsFutureInextendibleOn (IciExtend future) (Ici 0) ∧
        ∀ s t, (future t, past s) ∈ closure {x : M × M | (cones).CausalLE x.1 x.2} ∧
          ¬ (cones).ChronoLT (past s) (future t) := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  rw [(cones).isStronglyCausalAt_iff] at hFail
  obtain ⟨U, hUFail⟩ := not_forall.mp hFail
  obtain ⟨hU, hNoNeighborhood⟩ := Classical.not_imp.mp hUFail
  obtain ⟨O, hOU, hpO, hO⟩ :=
    cov.exists_isConvexOpen_subset BoundarylessManifold.isInteriorPoint hU
  obtain ⟨K, hK, hpK, hKO⟩ := exists_compact_subset hO.isOpen hpO
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let V (n : ℕ) := Metric.ball p (r n) ∩ interior K
  have hV (n : ℕ) : V n ∈ 𝓝 p :=
    inter_mem (Metric.ball_mem_nhds p (by dsimp [r]; positivity))
      (isOpen_interior.mem_nhds hpK)
  have hVU (n : ℕ) : V n ⊆ U :=
    fun _ hx ↦ hOU (hKO (interior_subset hx.2))
  have hCurves (n : ℕ) : ∃ γ : ℝ → M, (cones).IsCausalCurveOn γ (Icc 0 1) ∧
      γ 0 ∈ V n ∧ γ 1 ∈ V n ∧ ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ K := by
    have hReturn : ¬ ∀ γ : ℝ → M, (cones).IsCausalCurveOn γ (Icc 0 1) →
        γ 0 ∈ V n → γ 1 ∈ V n → MapsTo γ (Icc 0 1) U := fun h ↦
      hNoNeighborhood ⟨V n, hV n, hVU n, h⟩
    obtain ⟨γ, hNoMap⟩ := not_forall.mp hReturn
    obtain ⟨hγ, hNoStart⟩ := Classical.not_imp.mp hNoMap
    obtain ⟨hStart, hNoEnd⟩ := Classical.not_imp.mp hNoStart
    obtain ⟨hEnd, hOut⟩ := Classical.not_imp.mp hNoEnd
    have hNoPoint : ¬ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := hOut
    obtain ⟨s, hsOut⟩ := not_forall.mp hNoPoint
    obtain ⟨hs, hsOut⟩ := Classical.not_imp.mp hsOut
    exact ⟨γ, hγ, hStart, hEnd, s, hs, fun hin ↦ hsOut (hOU (hKO hin))⟩
  choose γ hγ hStart hEnd hExit using hCurves
  have hExits (n : ℕ) := return_curve_first_exit hK.isClosed (hγ n).continuousOn
    (hStart n).2 (hEnd n).2 (hExit n)
  choose t ht hBoundary hPrefix using hExits
  have hStarts : Tendsto (fun n ↦ γ n 0) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.1 (hStart n).1).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hEnds : Tendsto (fun n ↦ γ n 1) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.1 (hEnd n).1).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hFrontier : IsCompact (K \ interior K) := hK.diff isOpen_interior
  obtain ⟨q, hq, φ, hφ, hqLim⟩ := hFrontier.tendsto_subseq hBoundary
  have hpq : p ≠ q := fun he ↦ hq.2 (he ▸ hpK)
  have hqO := hKO hq.1
  let w := cov.displacement O (p, q)
  have hPair : Tendsto (fun n ↦ (γ (φ n) 0, γ (φ n) (t (φ n)))) atTop (𝓝 (p, q)) :=
    (hStarts.comp hφ.tendsto_atTop).prodMk_nhds hqLim
  letI : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M :=
    IsManifold.of_le (n := 3) (by norm_num)
  have hDisp := ((hO.contMDiffOn_displacement (n := 1) le_rfl).continuousOn.continuousAt
    ((hO.isOpen.prod hO.isOpen).mem_nhds (x := (p, q)) ⟨hpO, hqO⟩)).tendsto.comp hPair
  have hGood (n : ℕ) : (cov.displacement O (γ n 0, γ n (t n))).2 ∈ (cones).cone (γ n 0) :=
    hO.displacement_mem_of_isCausalCurveOn hcov
      ((hγ n).mono (Icc_subset_Icc_right (ht n).2.le) ordConnected_Icc) (ht n).1
      (fun _ hs ↦ hKO (hPrefix n hs))
  have hwCone : w.2 ∈ (cones).cone w.proj := by
    have hw := o.isClosedConeBundle_coneStructure.mem_of_tendsto hDisp
      (Eventually.of_forall fun n ↦ Or.inl (hGood (φ n)))
    refine hw.resolve_right fun hZero ↦ hpq ?_
    have hExp := hO.exp_displacement (pq := (p, q)) ⟨hpO, hqO⟩
    change cov.expAt p w.2 = q at hExp
    rw [hZero] at hExp
    change cov.maximalGeodesic (⟨p, 0⟩ : TangentBundle I M) 1 = q at hExp
    simpa only [CovariantDerivative.maximalGeodesic_mk_zero] using hExp
  have hDom := cov.Icc_subset_geodesicDomain
    (hO.displacement_mem_expDomain (pq := (p, q)) ⟨hpO, hqO⟩)
  have hForward : (cones).CausalPrec p q := by
    have hC := (hcov.isPseudoMetricCompatible.isCausalCurveOn_maximalGeodesic hwCone).mono
      hDom ordConnected_Icc
    refine ⟨cov.maximalGeodesic w, hC, cov.maximalGeodesic_zero w, ?_⟩
    rw [(cov.maximalGeodesic_eq_expAt (hDom ⟨zero_le_one, le_rfl⟩)).2, one_smul]
    exact hO.exp_displacement (pq := (p, q)) ⟨hpO, hqO⟩
  have hSuffix (n : ℕ) : ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
      c 0 = γ n (t n) ∧ c 1 = γ n 1 :=
    (cones).causalPrec_iff_exists_isCausalPath.1
      ((hγ n).causalPrec_of_lt ⟨(ht n).1.le, (ht n).2.le⟩ ⟨zero_le_one, le_rfl⟩ (ht n).2)
  choose c hc hcStart hcEnd using hSuffix
  have hSuffixStart : Tendsto (fun n ↦ c (φ n) 0) atTop (𝓝 q) := by
    simpa only [hcStart, Function.comp_def] using hqLim
  have hSuffixEnd : Tendsto (fun n ↦ c (φ n) 1) atTop (𝓝 p) := by
    simpa only [hcEnd, Function.comp_def] using hEnds.comp hφ.tendsto_atTop
  rcases (cones).exists_tendsto_isCausalPath_or o.isClosedConeBundle_coneStructure
      (fun n ↦ hc (φ n)) hSuffixStart hSuffixEnd hpq.symm with hFinite | hInfinite
  · obtain ⟨_, _, Γ, _, _, hΓ, hΓStart, hΓEnd, _⟩ := hFinite
    have hBack : (cones).CausalPrec q p :=
      (cones).causalPrec_iff_exists_isCausalPath.2 ⟨Γ, hΓ, hΓStart, hΓEnd⟩
    exact (hCausal p (hForward.trans hBack)).elim
  · obtain ⟨_, _, _, future, past, _, _, hFuture, hFutureInf, hFutureAt, hPast,
      hPastInf, hPastAt, _, _, hCross⟩ := hInfinite
    refine ⟨q, hpq, hForward, past, future, hPastAt, hFutureAt, hPast, hPastInf,
      hFuture, hFutureInf, fun s t ↦ ⟨hCross t s, ?_⟩⟩
    intro hTimelike
    have hOpen : IsOpen {x : M × M | (cones).ChronoLT x.2 x.1} :=
      (cones).isOpen_chronoLT.preimage continuous_swap
    obtain ⟨z, hzT, hzC⟩ := mem_closure_iff_nhds.1 (hCross t s) _
      (hOpen.mem_nhds hTimelike)
    exact hCausal.isChronological z.1
      (ConeStructure.CausalLE.trans_chronoLT o.isCausallyPlain_coneStructure hzC hzT)

/-- A point of failed strong causality in a causal spacetime lies on an
    achronal causal curve with neither a past endpoint nor a future endpoint. -/
theorem hawking_penrose_achronal_causal_line_of_not_stronglyCausalAt
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    {p : M} (hFail : ¬ (cones).IsStronglyCausalAt p) :
    ∃ γ : ℝ → M, γ 0 = p ∧ (cones).IsCausalCurveOn γ univ ∧
      IsPastInextendibleOn γ univ ∧ IsFutureInextendibleOn γ univ ∧
      ∀ s t, ¬ (cones).ChronoLT (γ s) (γ t) := by
  classical
  obtain ⟨q, _, ⟨connector, hConnector, hFrom, hTo⟩, past, future, hPastAt, hFutureAt,
    hPast, hPastInf, hFuture, hFutureInf, hCross⟩ := hawking_penrose_return_rays o hcov hCausal hFail
  let tail (u : ℝ) := IciExtend future (1 * u + -1)
  have hShift : (fun u : ℝ ↦ 1 * u + -1) ⁻¹' Ici 0 = Ici 1 := by
    ext u
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro hu <;> linarith
  have hTail := hFuture.comp_mul_add_of_pos one_pos (-1)
  have hTailInf := (isFutureInextendibleIn_comp_mul_add_iff one_pos (b := -1)).2 hFutureInf
  rw [hShift] at hTail hTailInf
  have hTailAt : tail 1 = connector 1 := by
    change IciExtend future (1 * 1 + -1) = connector 1
    rw [show (1 : ℝ) * 1 + -1 = 0 by norm_num, IciExtend_of_mem future (self_mem_Ici : (0 : ℝ) ∈ Ici 0)]
    exact hFutureAt.trans hTo.symm
  let right := (Iic (1 : ℝ)).piecewise connector tail
  have hRight : (cones).IsCausalCurveOn right (Icc 0 1 ∪ Ici 1) :=
    hConnector.piecewise hTail (fun _ hu ↦ hu.2) subset_rfl
      ⟨zero_le_one, le_rfl⟩ self_mem_Ici hTailAt.symm
  have hRightSet : Icc (0 : ℝ) 1 ∪ Ici 1 ⊆ Ici 0 :=
    union_subset (fun _ hu ↦ hu.1) fun _ hu ↦ mem_Ici.2 (zero_le_one.trans (mem_Ici.1 hu))
  have hGlue : IicExtend past 0 = right 0 := by
    rw [IicExtend_of_mem past (self_mem_Iic : (0 : ℝ) ∈ Iic 0)]
    rw [show right 0 = connector 0 from piecewise_eq_of_mem _ _ _ (mem_Iic.2 zero_le_one)]
    exact hPastAt.trans hFrom.symm
  let γ := (Iic (0 : ℝ)).piecewise (IicExtend past) right
  have hCover : Iic (0 : ℝ) ∪ (Icc 0 1 ∪ Ici 1) = univ := by
    refine eq_univ_of_forall fun u ↦ ?_
    rcases le_total u 0 with hu | hu
    · exact Or.inl hu
    rcases le_total u 1 with hv | hv
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inr (Or.inr hv)
  have hGamma : (cones).IsCausalCurveOn γ univ := by
    rw [← hCover]
    exact hPast.piecewise hRight subset_rfl hRightSet self_mem_Iic
      (Or.inl ⟨le_rfl, zero_le_one⟩) hGlue
  have hAgreePast : EqOn (IicExtend past) γ (Iic 0) := (piecewise_eqOn _ _ _).symm
  have hAgreeTail : EqOn tail γ (Ici 1) :=
    (eqOn_piecewise_Iic hTailAt.symm).trans
      ((eqOn_piecewise_Iic hGlue).mono fun _ hu ↦ mem_Ici.2 (zero_le_one.trans (mem_Ici.1 hu)))
  refine ⟨γ, (hAgreePast self_mem_Iic).symm.trans ?_, hGamma, ?_, ?_, ?_⟩
  · rw [IicExtend_of_mem past (self_mem_Iic : (0 : ℝ) ∈ Iic 0)]
    exact hPastAt
  · rw [← hCover]
    exact (isPastInextendibleIn_union_iff hRightSet self_mem_Iic).2
      (hPastInf.congr hAgreePast)
  · rw [← hCover]
    apply (isFutureInextendibleIn_union_iff subset_rfl (Or.inl ⟨le_rfl, zero_le_one⟩)).2
    exact (isFutureInextendibleIn_union_iff (s := Icc 0 1) (fun _ hu ↦ hu.2) self_mem_Ici).2
      (hTailInf.congr hAgreeTail)
  · intro s t hTimelike
    have pointOrder {x y : ℝ} (hxy : x ≤ y) : (cones).CausalLE (γ x) (γ y) :=
      hGamma.causalLE_of_le (mem_univ x) (mem_univ y) hxy
    let a := min s 0
    let b := max t 1
    have ha : a ≤ 0 := min_le_right _ _
    have hb : 1 ≤ b := le_max_right _ _
    have hLeft := pointOrder (min_le_left s 0)
    have hRight := pointOrder (le_max_left t 1)
    have hAB := ConeStructure.ChronoLT.trans_causalLE o.isCausallyPlain_coneStructure
      (ConeStructure.CausalLE.trans_chronoLT o.isCausallyPlain_coneStructure hLeft hTimelike) hRight
    have hPastValue : γ a = past ⟨a, ha⟩ :=
      (hAgreePast ha).symm.trans (IicExtend_of_mem past ha)
    have hbShift : 1 * b + -1 ∈ Ici (0 : ℝ) := by
      change 0 ≤ 1 * b + -1
      linarith
    have hFutureValue : γ b = future ⟨1 * b + -1, hbShift⟩ :=
      (hAgreeTail hb).symm.trans (IciExtend_of_mem future hbShift)
    rw [hPastValue, hFutureValue] at hAB
    exact (hCross _ _).2 hAB

end Coelestis.GeneralRelativity
