import CoelestisShared.HawkingPenrosePathPortion
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder

/-!
# GR-14 · A causal path limit with an escaping endpoint

When initial points converge and final points escape every compact set,
the distance between endpoints in the pinned proper bump embedding
tends to infinity. This forces the embedded path variation to tend to
infinity. The vendor long-path limit theorem then yields a future
inextendible causal ray and locally uniform convergence after monotone
changes of parameter. The result applies to each half of a sequence
marked at crossings of a compact causal bottleneck, using the reverse
cone for its past half.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Uses the proper embedding and
bounded variation argument of the pinned two-ended limit proof. Written
by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap
open scoped Topology Manifold ENNReal NNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M] {C : ConeStructure I M}

/-- A convergent starting point and final endpoints escaping compact sets give a future
    inextendible limit ray after reparametrization and subsequence extraction. -/
theorem hawking_penrose_future_limit_of_escaping_path_endpoints
    (hClosed : C.IsClosedConeBundle)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, C.IsCausalPath (c n))
    {p : M} (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p))
    (hEscape : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, c n 1 ∉ K) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Ici (0 : ℝ), unitInterval)) (Γ : C(Ici (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, Monotone (σ n) ∧ σ n ⟨0, self_mem_Ici⟩ = 0) ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧
      IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧ Γ ⟨0, self_mem_Ici⟩ = p ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨ι, fs, _⟩ := SmoothBumpCovering.exists_isSubordinate (M := M) I isClosed_univ
    (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨w, hwOne, hwFinite⟩ := fs.exists_weight
  have hw (i : ι) : w i ≠ 0 := (zero_lt_one.trans_le (hwOne i)).ne'
  let Ψ := fs.lpEmbedding w
  have hΨc : Continuous Ψ := fs.continuous_lpEmbedding w
  have hΨinj : Function.Injective Ψ := fs.injective_lpEmbedding w hw
  have hΨUpper := fs.exists_dist_lpEmbedding_le w
  have hΨLower : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤ A * dist (Ψ y) (Ψ z) :=
    fun x ↦ fs.exists_dist_extChartAt_le w hw (mem_univ x)
  have hΨCompact := fs.isCompact_preimage_closedBall w hwFinite
  let path (n : ℕ) := Set.IccExtend zero_le_one (c n)
  have hAt (n : ℕ) (t : unitInterval) : path n t = c n t := IccExtend_val _ _ _
  have hVariation : ∀ n, BoundedVariationOn (Ψ ∘ path n) (Icc 0 1) := by
    intro n
    obtain ⟨L, hL⟩ := ((hc n).isLocallyLipschitzCurveOn.locallyLipschitzOn_comp
      hΨUpper).exists_lipschitzOnWith_of_compact isCompact_Icc
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_)
      (hL.comp_eVariationOn_le (g := id) (mapsTo_id _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_id_Icc 0 1).le
  let len (n : ℕ) := (eVariationOn (Ψ ∘ path n) (Icc 0 1)).toReal
  have hEnds (n : ℕ) : dist (Ψ (c n 1)) (Ψ (c n 0)) ≤ len n := by
    have h := ENNReal.toReal_mono (hVariation n)
      (eVariationOn.edist_le (Ψ ∘ path n) (right_mem_Icc.2 zero_le_one)
        (left_mem_Icc.2 zero_le_one))
    have hOne : path n 1 = c n 1 := hAt n 1
    have hZero : path n 0 = c n 0 := hAt n 0
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h
    change dist (Ψ (path n 1)) (Ψ (path n 0)) ≤ len n at h
    rwa [hOne, hZero] at h
  have hDiverge : Tendsto len atTop atTop := by
    refine tendsto_atTop.2 fun L ↦ ?_
    let K := Ψ ⁻¹' Metric.closedBall (Ψ p) (L + 1)
    filter_upwards [hEscape K (hΨCompact _ _),
      ((hΨc.tendsto p).comp hp).eventually (Metric.ball_mem_nhds (Ψ p) one_pos)] with n hOut hStart
    have hFar : L + 1 < dist (Ψ (c n 1)) (Ψ p) :=
      lt_of_not_ge fun h ↦ hOut (Metric.mem_closedBall.2 h)
    have hNear : dist (Ψ (c n 0)) (Ψ p) < 1 := Metric.mem_ball.1 hStart
    linarith [hEnds n, dist_triangle (Ψ (c n 1)) (Ψ (c n 0)) (Ψ p)]
  obtain ⟨φ, σ, Γ, hφ, hσ, hΓ, hInf, hOrigin, hConv, _⟩ :=
    ConeStructure.exists_tendsto_isFutureInextendible_of_tendsto_eVariationOn
      (C := C) (Cn := fun _ ↦ C) (fun _ ↦ hClosed) (fun _ ↦ antitone_const)
      (fun _ ↦ iInf_const.symm) hΨUpper hΨLower hΨinj hΨCompact hc hVariation hDiverge hp
  exact ⟨φ, σ ∘ φ, Γ, hφ, fun n ↦ hσ (φ n), hΓ, hInf, hOrigin, hConv⟩

private theorem portion_zero (a b : unitInterval) : hawkingPenrosePathPortion a b 0 = a := by
  apply Subtype.ext
  change ((b : ℝ) - a) * 0 + a = a
  ring

private theorem portion_one (a b : unitInterval) : hawkingPenrosePathPortion a b 1 = b := by
  apply Subtype.ext
  change ((b : ℝ) - a) * 1 + a = b
  ring

private theorem portion_causal {c : C(unitInterval, M)} (hc : C.IsCausalPath c)
    {a b : unitInterval} (hab : a < b) : C.IsCausalPath (c.comp (hawkingPenrosePathPortion a b)) := by
  let f (t : ℝ) := ((b : ℝ) - a) * t + a
  have hPath : C.IsCausalCurveOn (Set.IccExtend zero_le_one c) (Icc 0 1) := hc
  have hCurve := hPath.comp_mul_add_of_pos (sub_pos.2 hab) (a : ℝ)
  have hMap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ Icc 0 1 :=
    (hawkingPenrosePathPortion a b ⟨t, ht⟩).2
  refine (hCurve.mono (fun t ht ↦ hMap t ht) ordConnected_Icc).congr fun t ht ↦ ?_
  change Set.IccExtend zero_le_one c (f t) =
    Set.IccExtend zero_le_one (c.comp (hawkingPenrosePathPortion a b)) t
  rw [IccExtend_of_mem _ _ (hMap t ht), IccExtend_of_mem _ _ ht] <;> rfl

private theorem portion_reverse_causal {c : C(unitInterval, M)} (hc : C.IsCausalPath c)
    {a b : unitInterval} (hab : b < a) :
    C.reverse.IsCausalPath (c.comp (hawkingPenrosePathPortion a b)) := by
  let f (t : ℝ) := ((b : ℝ) - a) * t + a
  have hPath : C.IsCausalCurveOn (Set.IccExtend zero_le_one c) (Icc 0 1) := hc
  have hCurve := hPath.comp_mul_add_of_neg (sub_neg.2 hab) (a : ℝ)
  have hMap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ Icc 0 1 :=
    (hawkingPenrosePathPortion a b ⟨t, ht⟩).2
  refine (hCurve.mono (fun t ht ↦ hMap t ht) ordConnected_Icc).congr fun t ht ↦ ?_
  change Set.IccExtend zero_le_one c (f t) =
    Set.IccExtend zero_le_one (c.comp (hawkingPenrosePathPortion a b)) t
  rw [IccExtend_of_mem _ _ (hMap t ht), IccExtend_of_mem _ _ ht] <;> rfl

/-- Marked paths with both endpoints escaping compact sets have synchronized past and future
    limits through a point of the compact marking set. The limits are inextendible and glue
    to an ambient causal curve. Both half-path convergences retain the original paths. -/
theorem hawking_penrose_marked_escaping_path_limits
    (hClosed : C.IsClosedConeBundle)
    {K : Set M} (hK : IsCompact K) {c : ℕ → C(unitInterval, M)}
    (hc : ∀ n, C.IsCausalPath (c n)) (mark : ℕ → unitInterval)
    (hInterior : ∀ n, (0 : ℝ) < mark n ∧ (mark n : ℝ) < 1)
    (hMark : ∀ n, c n (mark n) ∈ K)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, c n 0 ∉ L ∧ c n 1 ∉ L) :
    ∃ (φ : ℕ → ℕ) (x : M) (σPast σFuture : ℕ → C(Ici (0 : ℝ), unitInterval))
      (ΓPast ΓFuture : C(Ici (0 : ℝ), M)),
      let Γ := (Iic (0 : ℝ)).piecewise (fun t ↦ IciExtend ΓPast (-t)) (IciExtend ΓFuture)
      StrictMono φ ∧ x ∈ K ∧ Γ 0 = x ∧ C.IsCausalCurveOn Γ univ ∧
      IsPastInextendibleOn Γ univ ∧ IsFutureInextendibleOn Γ univ ∧
      ΓPast ⟨0, self_mem_Ici⟩ = x ∧ ΓFuture ⟨0, self_mem_Ici⟩ = x ∧
      (∀ n, Monotone (σPast n) ∧ Monotone (σFuture n) ∧
        σPast n ⟨0, self_mem_Ici⟩ = 0 ∧ σFuture n ⟨0, self_mem_Ici⟩ = 0) ∧
      Tendsto (fun n ↦ (c (φ n)).comp
        ((hawkingPenrosePathPortion (mark (φ n)) 0).comp (σPast n))) atTop (𝓝 ΓPast) ∧
      Tendsto (fun n ↦ (c (φ n)).comp
        ((hawkingPenrosePathPortion (mark (φ n)) 1).comp (σFuture n))) atTop (𝓝 ΓFuture) := by
  classical
  haveI : FirstCountableTopology M := I.firstCountableTopology M
  obtain ⟨x, hx, ψ, hψ, hxLim⟩ := hK.tendsto_subseq hMark
  let suffix (n : ℕ) := (c n).comp (hawkingPenrosePathPortion (mark n) 1)
  let pastPortion (n : ℕ) := (c n).comp (hawkingPenrosePathPortion (mark n) 0)
  have hSuffix (n : ℕ) : C.IsCausalPath (suffix n) :=
    portion_causal (hc n) (hInterior n).2
  have hPrefix (n : ℕ) : C.reverse.IsCausalPath (pastPortion n) :=
    portion_reverse_causal (hc n) (hInterior n).1
  have hSuffixStart : Tendsto (fun n ↦ suffix (ψ n) 0) atTop (𝓝 x) := by
    simpa only [suffix, ContinuousMap.comp_apply, portion_zero, Function.comp_def] using hxLim
  have hSuffixEnd (L : Set M) (hL : IsCompact L) :
      ∀ᶠ n in atTop, suffix (ψ n) 1 ∉ L := by
    simpa only [suffix, ContinuousMap.comp_apply, portion_one] using
      hψ.tendsto_atTop.eventually ((hEscape L hL).mono fun _ h ↦ h.2)
  obtain ⟨χ, σFuture, ΓFuture, hχ, hσFuture, hFutureRay, hFutureInf, hFutureAt, hFutureLim⟩ :=
    hawking_penrose_future_limit_of_escaping_path_endpoints hClosed (fun n ↦ hSuffix (ψ n))
      hSuffixStart hSuffixEnd
  have hPrefixStart : Tendsto (fun n ↦ pastPortion (ψ (χ n)) 0) atTop (𝓝 x) := by
    simpa only [pastPortion, ContinuousMap.comp_apply, portion_zero, Function.comp_def] using
      hxLim.comp hχ.tendsto_atTop
  have hPrefixEnd (L : Set M) (hL : IsCompact L) :
      ∀ᶠ n in atTop, pastPortion (ψ (χ n)) 1 ∉ L := by
    simpa only [pastPortion, ContinuousMap.comp_apply, portion_one, Function.comp_def] using
      (hψ.tendsto_atTop.comp hχ.tendsto_atTop).eventually ((hEscape L hL).mono fun _ h ↦ h.1)
  obtain ⟨κ, σPast, ΓPast, hκ, hσPast, hPastRev, hPastRevInf, hPastAt, hPastLim⟩ :=
    hawking_penrose_future_limit_of_escaping_path_endpoints hClosed.reverse (fun n ↦ hPrefix (ψ (χ n)))
      hPrefixStart hPrefixEnd
  let φ (n : ℕ) := ψ (χ (κ n))
  let past (t : ℝ) := IciExtend ΓPast (-t)
  let future := IciExtend ΓFuture
  let Γ := (Iic (0 : ℝ)).piecewise past future
  have hPreimage : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext t; simp
  have hPastRay := hPastRev.comp_neg
  rw [ConeStructure.reverse_reverse, hPreimage] at hPastRay
  have hPastInf := isPastInextendibleIn_comp_neg_iff.2 hPastRevInf
  rw [hPreimage] at hPastInf
  have hPast0 : past 0 = x := by
    simp only [past, neg_zero]
    exact (IciExtend_of_mem _ self_mem_Ici).trans hPastAt
  have hFuture0 : future 0 = x := (IciExtend_of_mem _ self_mem_Ici).trans hFutureAt
  have hJoin : past 0 = future 0 := hPast0.trans hFuture0.symm
  have hCover : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
  have hΓ : C.IsCausalCurveOn Γ univ := by
    rw [← hCover]
    exact hPastRay.piecewise hFutureRay subset_rfl subset_rfl self_mem_Iic self_mem_Ici hJoin
  have hΓPast : IsPastInextendibleOn Γ univ := by
    rw [← hCover]
    exact (isPastInextendibleIn_union_iff subset_rfl self_mem_Iic).2
      (hPastInf.congr (piecewise_eqOn _ _ _).symm)
  have hΓFuture : IsFutureInextendibleOn Γ univ := by
    rw [← hCover]
    exact (isFutureInextendibleIn_union_iff subset_rfl self_mem_Ici).2
      (hFutureInf.congr (eqOn_piecewise_Iic hJoin))
  have hΓ0 : Γ 0 = x :=
    (piecewise_eq_of_mem _ _ _ (self_mem_Iic : (0 : ℝ) ∈ Iic 0)).trans hPast0
  refine ⟨φ, x, σPast, σFuture ∘ κ, ΓPast, ΓFuture, hψ.comp (hχ.comp hκ), hx,
    hΓ0, hΓ, hΓPast, hΓFuture, hPastAt, hFutureAt, fun n ↦ ⟨(hσPast n).1, (hσFuture (κ n)).1,
    (hσPast n).2, (hσFuture (κ n)).2⟩, ?_, ?_⟩
  · exact hPastLim.congr fun n ↦ by ext t; rfl
  · exact (hFutureLim.comp hκ.tendsto_atTop).congr fun n ↦ by ext t; rfl

/-- The synchronized half-path clocks join at the marked parameter. The full original
    paths then converge in the compact-open topology on the entire real line. -/
theorem hawking_penrose_joined_escaping_path_limit
    (hClosed : C.IsClosedConeBundle)
    {K : Set M} (hK : IsCompact K) {c : ℕ → C(unitInterval, M)}
    (hc : ∀ n, C.IsCausalPath (c n)) (mark : ℕ → unitInterval)
    (hInterior : ∀ n, (0 : ℝ) < mark n ∧ (mark n : ℝ) < 1)
    (hMark : ∀ n, c n (mark n) ∈ K)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, c n 0 ∉ L ∧ c n 1 ∉ L) :
    ∃ (φ : ℕ → ℕ) (x : M) (θ : ℕ → C(ℝ, unitInterval)) (Γ : C(ℝ, M)),
      StrictMono φ ∧ x ∈ K ∧ Γ 0 = x ∧ C.IsCausalCurveOn Γ univ ∧
      IsPastInextendibleOn Γ univ ∧ IsFutureInextendibleOn Γ univ ∧
      (∀ n, Monotone (θ n) ∧ θ n 0 = mark (φ n)) ∧
      Tendsto (fun n ↦ (c (φ n)).comp (θ n)) atTop (𝓝 Γ) := by
  classical
  obtain ⟨φ, x, σP, σF, ΓP, ΓF, hφ, hx, hAt, hΓ, hPast, hFuture,
    hP0, hF0, hClocks, hConvP, hConvF⟩ :=
    hawking_penrose_marked_escaping_path_limits hClosed hK hc mark hInterior hMark hEscape
  let P (n : ℕ) := (hawkingPenrosePathPortion (mark (φ n)) 0).comp (σP n)
  let F (n : ℕ) := (hawkingPenrosePathPortion (mark (φ n)) 1).comp (σF n)
  let p (n : ℕ) (t : ℝ) := IciExtend (P n) (-t)
  let f (n : ℕ) := IciExtend (F n)
  have hp0 (n : ℕ) : p n 0 = mark (φ n) := by
    dsimp only [p]
    rw [neg_zero, IciExtend_of_mem _ self_mem_Ici]
    exact (congrArg (hawkingPenrosePathPortion (mark (φ n)) 0) (hClocks n).2.2.1).trans
      (portion_zero _ _)
  have hf0 (n : ℕ) : f n 0 = mark (φ n) := by
    dsimp only [f]
    rw [IciExtend_of_mem _ self_mem_Ici]
    exact (congrArg (hawkingPenrosePathPortion (mark (φ n)) 1) (hClocks n).2.2.2).trans
      (portion_zero _ _)
  have hpMono (n : ℕ) : MonotoneOn (p n) (Iic 0) := by
    intro a ha b hb hab
    have ha' : -a ∈ Ici (0 : ℝ) := by simpa using ha
    have hb' : -b ∈ Ici (0 : ℝ) := by simpa using hb
    change IciExtend (P n) (-a) ≤ IciExtend (P n) (-b)
    rw [IciExtend_of_mem _ ha', IciExtend_of_mem _ hb']
    have h := (hClocks n).1 (show (⟨-b, hb'⟩ : Ici (0 : ℝ)) ≤ ⟨-a, ha'⟩ from
      neg_le_neg hab)
    change ((0 : ℝ) - mark (φ n)) * (σP n ⟨-a, ha'⟩ : ℝ) + mark (φ n) ≤
      (0 - mark (φ n)) * (σP n ⟨-b, hb'⟩ : ℝ) + mark (φ n)
    exact add_le_add_left (mul_le_mul_of_nonpos_left (show _ ≤ (_ : ℝ) from h)
      (sub_nonpos.2 (mark (φ n)).2.1)) _
  have hfMono (n : ℕ) : MonotoneOn (f n) (Ici 0) := by
    intro a ha b hb hab
    change IciExtend (F n) a ≤ IciExtend (F n) b
    rw [IciExtend_of_mem _ ha, IciExtend_of_mem _ hb]
    have h := (hClocks n).2.1 (show (⟨a, ha⟩ : Ici (0 : ℝ)) ≤ ⟨b, hb⟩ from hab)
    change ((1 : ℝ) - mark (φ n)) * (σF n ⟨a, ha⟩ : ℝ) + mark (φ n) ≤
      (1 - mark (φ n)) * (σF n ⟨b, hb⟩ : ℝ) + mark (φ n)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (show _ ≤ (_ : ℝ) from h)
      (sub_nonneg.2 (mark (φ n)).2.2)) _
  let θ (n : ℕ) : C(ℝ, unitInterval) :=
    ⟨(Iic 0).piecewise (p n) (f n),
      Continuous.piecewise
        (fun t ht ↦ by
          obtain rfl : t = 0 := mem_singleton_iff.1 (frontier_Iic_subset 0 ht)
          exact (hp0 n).trans (hf0 n).symm)
        ((continuous_IciExtend_iff.2 (P n).continuous).comp continuous_neg)
        (continuous_IciExtend_iff.2 (F n).continuous)⟩
  let gP (t : ℝ) := IciExtend ΓP (-t)
  let gF := IciExtend ΓF
  let Γ : C(ℝ, M) :=
    ⟨(Iic 0).piecewise gP gF, continuousOn_univ.1 hΓ.continuousOn⟩
  have hJoin : gP 0 = gF 0 := by
    dsimp only [gP, gF]
    rw [neg_zero, IciExtend_of_mem _ self_mem_Ici, IciExtend_of_mem _ self_mem_Ici]
    exact hP0.trans hF0.symm
  have hP (n : ℕ) : EqOn (θ n) (p n) (Iic 0) := piecewise_eqOn _ _ _
  have hF (n : ℕ) : EqOn (θ n) (f n) (Ici 0) :=
    (eqOn_piecewise_Iic ((hp0 n).trans (hf0 n).symm)).symm
  have hΓP : EqOn Γ gP (Iic 0) := piecewise_eqOn _ _ _
  have hΓF : EqOn Γ gF (Ici 0) := (eqOn_piecewise_Iic hJoin).symm
  refine ⟨φ, x, θ, Γ, hφ, hx, hAt, hΓ, hPast, hFuture, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    by_cases hb : b ∈ Iic (0 : ℝ)
    · have ha := hab.trans hb
      rw [hP n ha, hP n hb]
      exact hpMono n ha hb hab
    · have hb' : b ∈ Ici (0 : ℝ) := mem_Ici.2 (lt_of_not_ge (fun h ↦ hb (mem_Iic.2 h))).le
      by_cases ha : a ∈ Iic (0 : ℝ)
      · rw [hP n ha, hF n hb']
        calc
          p n a ≤ p n 0 := hpMono n ha self_mem_Iic ha
          _ = f n 0 := (hp0 n).trans (hf0 n).symm
          _ ≤ f n b := hfMono n self_mem_Ici hb' hb'
      · have ha' : a ∈ Ici (0 : ℝ) := mem_Ici.2 (lt_of_not_ge (fun h ↦ ha (mem_Iic.2 h))).le
        rw [hF n ha', hF n hb']
        exact hfMono n ha' hb' hab
  · exact (hP n self_mem_Iic).trans (hp0 n)
  · refine ContinuousMap.tendsto_nhds_compactOpen.2 fun L hL U hU hMaps ↦ ?_
    have hCompact (S : Set ℝ) (hS : IsCompact S) :
        IsCompact {t : Ici (0 : ℝ) | (t : ℝ) ∈ S} := by
      have he : Subtype.val '' {t : Ici (0 : ℝ) | (t : ℝ) ∈ S} = S ∩ Ici 0 := by
        ext t
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨hu, u.2⟩
        · exact fun ht ↦ ⟨⟨t, ht.2⟩, ht.1, rfl⟩
      exact Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (he.symm ▸ hS.inter_right isClosed_Ici)
    have hPastMaps : MapsTo ΓP {t : Ici (0 : ℝ) | (t : ℝ) ∈ Neg.neg '' L} U := by
      intro t ht
      obtain ⟨a, ha, hae⟩ := ht
      have ht' : -(t : ℝ) ∈ L := by rwa [← hae, neg_neg]
      have he := hΓP (mem_Iic.2 (neg_nonpos.mpr (mem_Ici.1 t.2)))
      dsimp only [gP] at he
      rw [neg_neg, IciExtend_of_mem _ t.2] at he
      exact he ▸ hMaps ht'
    have hFutureMaps : MapsTo ΓF {t : Ici (0 : ℝ) | (t : ℝ) ∈ L} U := by
      intro t ht
      have he := hΓF t.2
      dsimp only [gF] at he
      rw [IciExtend_of_mem _ t.2] at he
      exact he ▸ hMaps ht
    have hEP := ContinuousMap.tendsto_nhds_compactOpen.1 hConvP _
      (hCompact _ (hL.image continuous_neg)) U hU hPastMaps
    have hEF := ContinuousMap.tendsto_nhds_compactOpen.1 hConvF _
      (hCompact _ hL) U hU hFutureMaps
    filter_upwards [hEP, hEF] with n hnP hnF
    intro t ht
    change c (φ n) (θ n t) ∈ U
    by_cases h : t ∈ Iic (0 : ℝ)
    · have ht' : -t ∈ Ici (0 : ℝ) := by simpa using h
      rw [hP n h]
      dsimp only [p]
      rw [IciExtend_of_mem _ ht']
      exact hnP (show (⟨-t, ht'⟩ : Ici (0 : ℝ)) ∈ _ from ⟨t, ht, rfl⟩)
    · have ht' : t ∈ Ici (0 : ℝ) := mem_Ici.2 (lt_of_not_ge (fun hz ↦ h (mem_Iic.2 hz))).le
      rw [hF n ht']
      dsimp only [f]
      rw [IciExtend_of_mem _ ht']
      exact hnF (show (⟨t, ht'⟩ : Ici (0 : ℝ)) ∈ _ from ht)

/-- Compact-open convergence on an interior window controls the full interval of the original
    path parameters between its two reparametrized endpoints. When the limit endpoints
    differ, this original interval eventually has strictly positive parameter width. -/
theorem hawking_penrose_eventually_original_window_inside_open
    {c : ℕ → C(unitInterval, M)}
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)}
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b)
    {U : Set M} (hU : IsOpen U) (hΓ : MapsTo Γ (Icc a b) U) :
    ∀ᶠ n in atTop, σ n a < σ n b ∧ MapsTo (c n) (Icc (σ n a) (σ n b)) U := by
  have hImage : Subtype.val '' (Icc a b : Set (Ici (0 : ℝ))) = Icc (a : ℝ) (b : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, a.2.trans hy.1⟩, hy, rfl⟩
  have hCompact : IsCompact (Icc a b) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (hImage.symm ▸ isCompact_Icc)
  have hEventually := hConv.eventually
    ((ContinuousMap.isOpen_setOfPred_mapsTo hCompact hU).mem_nhds hΓ)
  have hAt (t : Ici (0 : ℝ)) : Tendsto (fun n ↦ c n (σ n t)) atTop (𝓝 (Γ t)) := by
    simpa only [Function.comp_def, ContinuousMap.comp_apply] using
      ((continuous_eval_const t).tendsto Γ).comp hConv
  have hPairs : ∀ᶠ n in atTop, (c n (σ n a), c n (σ n b)) ∈ (Set.diagonal M)ᶜ :=
    ((hAt a).prodMk_nhds (hAt b)).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds (show (Γ a, Γ b) ∈ (Set.diagonal M)ᶜ from hDistinct))
  filter_upwards [hEventually, hPairs] with n hn hPair
  have hLt : σ n a < σ n b := lt_of_le_of_ne (hσ n hab) fun he ↦ hPair (congrArg (c n) he)
  refine ⟨hLt, fun t ht ↦ ?_⟩
  have hCont := continuous_IciExtend_iff.2 (σ n).continuous
  have hBetween := intermediate_value_Icc (show (a : ℝ) ≤ b from hab) hCont.continuousOn
  have hEndpoints : t ∈ Icc (IciExtend (σ n) a) (IciExtend (σ n) b) := by
    simpa only [IciExtend_of_mem _ a.2, IciExtend_of_mem _ b.2] using ht
  obtain ⟨r, hr, hrt⟩ := hBetween hEndpoints
  have hr0 : r ∈ Ici (0 : ℝ) := mem_Ici.2 ((mem_Ici.1 a.2).trans hr.1)
  rw [IciExtend_of_mem _ hr0] at hrt
  rw [← hrt]
  exact hn (show (⟨r, hr0⟩ : Ici (0 : ℝ)) ∈ Icc a b from hr)

end Coelestis.GeneralRelativity
