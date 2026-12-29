import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# GR-14 · Future development and chronological boundary rays

For a compact source, a point on the boundary of its chronological future
outside its horismos has a past-inextendible causal ray contained in that
same part of the boundary. This uses the two-ended limit theorem and
causal push-up, without assuming closed causal futures.

Future development here means that every past-inextendible causal
half-line ending at the point meets the prescribed set. A causal segment
ending in this development must cross that set if it starts at the
endpoint of a past-inextendible ray avoiding the set. Applied to a
timelike orbit through a compact achronal cut, arbitrarily late visits
to the development give escaping endpoint pairs with mandatory causal
crossings. Existence of such a future orbit is a separate horizon step.

Causal background: Minguzzi, Causality theory for closed cone structures
with applications, arXiv:1709.06494, Lemma 2.7 and Definition 2.31.
Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C : ConeStructure I M}

/-- Future development tested by past-inextendible causal half-lines with endpoint at zero. -/
def hawkingPenroseFutureDevelopment (C : ConeStructure I M) (K : Set M) : Set M :=
  {q | ∀ η : ℝ → M, C.IsCausalCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
    η 0 = q → ∃ t ∈ Iic (0 : ℝ), η t ∈ K}

/-- A causal segment from the end of a past ray avoiding a set to its future development
    crosses the set. -/
theorem hawking_penrose_causal_segment_crosses_development
    {K : Set M} {ρ δ : ℝ → M}
    (hρ : C.IsCausalCurveOn ρ (Iic 0)) (hInext : IsPastInextendibleOn ρ (Iic 0))
    (hAvoid : ∀ t ∈ Iic (0 : ℝ), ρ t ∉ K)
    (hδ : C.IsCausalCurveOn δ (Icc 0 1)) (hJoin : ρ 0 = δ 0)
    (hEnd : δ 1 ∈ hawkingPenroseFutureDevelopment C K) :
    ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K := by
  classical
  let joined := (Iic (0 : ℝ)).piecewise ρ δ
  have hUnion : Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 := by
    ext t
    refine ⟨fun ht ↦ ht.elim (fun hs ↦ (mem_Iic.1 hs).trans zero_le_one) (fun hs ↦ hs.2), ?_⟩
    intro ht
    rcases le_total t 0 with hs | hs
    · exact Or.inl hs
    · exact Or.inr ⟨hs, ht⟩
  have hJoined : C.IsCausalCurveOn joined (Iic 1) := by
    rw [← hUnion]
    exact hρ.piecewise hδ subset_rfl (fun _ ht ↦ ht.1) self_mem_Iic
      ⟨le_rfl, zero_le_one⟩ hJoin
  have hJoinedInf : IsPastInextendibleOn joined (Iic 1) := by
    rw [← hUnion]
    exact (isPastInextendibleIn_union_iff (s := Iic (0 : ℝ)) (t := Icc 0 1)
      (fun _ ht ↦ ht.1) self_mem_Iic).2
      (hInext.congr (piecewise_eqOn _ _ _).symm)
  have hShift : (fun u : ℝ ↦ 1 * u + 1) ⁻¹' Iic 1 = Iic 0 := by
    ext u
    simp only [mem_preimage, mem_Iic, one_mul, add_le_iff_nonpos_left]
  have hShiftC := hJoined.comp_mul_add_of_pos one_pos 1
  have hShiftInf := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := 1)).2 hJoinedInf
  rw [hShift] at hShiftC hShiftInf
  have hAt : joined (1 * 0 + 1) = δ 1 := by
    simp only [mul_zero, zero_add]
    exact piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 zero_lt_one)
  obtain ⟨u, hu, hHit⟩ := hEnd _ hShiftC hShiftInf hAt
  let t := 1 * u + 1
  have ht : t ≤ 1 := by dsimp [t]; linarith [mem_Iic.1 hu]
  rcases le_total t 0 with hBefore | hAfter
  · have hPastHit : ρ t ∈ K := by
      exact (piecewise_eq_of_mem (Iic (0 : ℝ)) ρ δ (mem_Iic.2 hBefore)) ▸ hHit
    exact (hAvoid t hBefore hPastHit).elim
  · have hSegmentHit : δ t ∈ K :=
      (eqOn_piecewise_Iic hJoin hAfter).symm ▸ hHit
    exact ⟨t, ⟨hAfter, ht⟩, hSegmentHit⟩

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- A past-inextendible causal ray through a chronological boundary point outside the horismos
    remains on the boundary and avoids the horismos. -/
theorem hawking_penrose_past_ray_on_frontier_outside_horismos
    [T2Space M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    {S : Set M} (hS : IsCompact S)
    (hFuture : ∀ x ∈ S, x ∈ closure (C.chronoFuture {x}))
    {q : M} (hFront : q ∈ frontier (C.chronoFuture S)) (hNo : q ∉ C.horismosFuture S) :
    ∃ η : ℝ → M, η 0 = q ∧ C.IsCausalCurveOn η (Iic 0) ∧ IsPastInextendibleOn η (Iic 0) ∧
      MapsTo η (Iic 0) (frontier (C.chronoFuture S) \ C.horismosFuture S) := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric M
  have hOpen := C.isOpen_chronoFuture S
  change q ∈ closure (C.chronoFuture S) \ interior (C.chronoFuture S) at hFront
  have hOutside : q ∉ C.chronoFuture S := by simpa only [hOpen.interior_eq] using hFront.2
  have hNotJ : q ∉ C.causalFuture S := fun hq ↦ hNo ⟨hq, hOutside⟩
  obtain ⟨point, hPoint, hLim⟩ := mem_closure_iff_seq_limit.1 hFront.1
  have hStart (n : ℕ) : ∃ x ∈ S, C.ChronoLT x (point n) := hPoint n
  choose start hStart hTimelike using hStart
  obtain ⟨p, hp, φ, hφ, hpLim⟩ := hS.tendsto_subseq hStart
  have hpq : p ≠ q := fun h ↦ hNotJ ⟨q, h ▸ hp, C.causalLE_refl q⟩
  have hPaths (n : ℕ) : ∃ c : C(unitInterval, M), C.IsCausalPath c ∧
      c 0 = start n ∧ c 1 = point n :=
    C.causalPrec_iff_exists_isCausalPath.1 (hTimelike n).causalPrec
  choose c hc hcStart hcEnd using hPaths
  have hStartLim : Tendsto (fun n ↦ c (φ n) 0) atTop (𝓝 p) := by
    simpa only [hcStart, Function.comp_def] using hpLim
  have hEndLim : Tendsto (fun n ↦ c (φ n) 1) atTop (𝓝 q) := by
    simpa only [hcEnd, Function.comp_def] using hLim.comp hφ.tendsto_atTop
  have hPathIn (n : ℕ) (t : unitInterval) : c n t ∈ C.causalFuture S := by
    have hCurve : C.IsCausalCurveOn (Set.IccExtend (zero_le_one' ℝ) (c n)) (Icc 0 1) := hc n
    have hRel := hCurve.causalLE_of_le (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      t.2 t.2.1
    rw [IccExtend_of_mem _ _ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩),
      IccExtend_of_mem _ _ t.2] at hRel
    change C.CausalLE (c n 0) (c n t) at hRel
    rw [hcStart] at hRel
    exact ⟨_, hStart n, hRel⟩
  rcases C.exists_tendsto_isCausalPath_or hClosed (fun n ↦ hc (φ n)) hStartLim hEndLim hpq
    with hFinite | hInfinite
  · obtain ⟨_, _, Γ, _, _, hΓ, hFrom, hTo, _⟩ := hFinite
    exact (hNotJ ⟨p, hp, (C.causalPrec_iff_exists_isCausalPath.2 ⟨Γ, hΓ, hFrom, hTo⟩).causalLE⟩).elim
  · obtain ⟨ψ, _, σ, _, η, _, _, _, _, _, hη, hInext, hAt, _, hηLim, _⟩ := hInfinite
    have hη₀ : IicExtend η 0 = q := by
      rw [IicExtend_of_mem η (self_mem_Iic : (0 : ℝ) ∈ Iic 0)]
      exact hAt
    refine ⟨IicExtend η, hη₀, hη, hInext, fun t ht ↦ ?_⟩
    have hTendsto : Tendsto (fun n ↦ c (φ (ψ n)) (σ n ⟨t, ht⟩)) atTop (𝓝 (η ⟨t, ht⟩)) := by
      simpa only [Function.comp_def, ContinuousMap.comp_apply] using
        (((continuous_eval_const ⟨t, ht⟩).tendsto η).comp hηLim)
    have hCl : IicExtend η t ∈ closure (C.chronoFuture S) := by
      rw [IicExtend_of_mem η ht]
      exact isClosed_closure.mem_of_tendsto hTendsto (Eventually.of_forall fun n ↦
        C.causalFuture_subset_closure_chronoFuture hPlain hFuture (hPathIn _ _))
    have hToQ := hη.causalLE_of_le ht self_mem_Iic ht
    rw [hη₀] at hToQ
    have hAvoid : IicExtend η t ∉ C.causalFuture S := by
      rintro ⟨x, hx, hxt⟩
      exact hNotJ ⟨x, hx, hxt.trans hToQ⟩
    exact ⟨⟨hCl, fun h ↦ hAvoid (C.chronoFuture_subset_causalFuture S (interior_subset h))⟩,
      fun h ↦ hAvoid h.1⟩

/-- Arbitrarily late visits to the future development of an achronal cut
    give escaping endpoint pairs whose joining causal curves cross that cut. -/
theorem hawking_penrose_causal_disconnection_of_development
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    {K : Set M} (hAchronal : C.IsAchronal K)
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ univ) (hZero : γ 0 ∈ K)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hLate : ∀ R : ℝ, ∃ t ≥ R, γ t ∈ hawkingPenroseFutureDevelopment C K) :
    ∃ p q : ℕ → M, (∀ n, C.ChronoLT (p n) (q n)) ∧
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
      ∀ (n : ℕ) (δ : ℝ → M), C.IsCausalCurveOn δ (Icc 0 1) →
        δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K := by
  classical
  choose later hLater hDevelop using hLate
  let r (n : ℕ) : ℝ := n + 1
  let p (n : ℕ) := γ (-r n)
  let q (n : ℕ) := γ (later (r n))
  have hCausal := hγ.isCausalCurveOn
  have hOpp : C.reverse.IsCausalCurveOn (fun t : ℝ ↦ γ (-t)) univ := by
    simpa only [preimage_univ] using hCausal.comp_neg
  have hOppInf : IsFutureInextendibleOn (fun t : ℝ ↦ γ (-t)) univ := by
    simpa only [preimage_univ] using isFutureInextendibleIn_comp_neg_iff.2 hPast
  have hPos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hR : Tendsto (fun n ↦ (⟨r n, mem_univ _⟩ : (univ : Set ℝ))) atTop atTop := by
    have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun t ↦ ?_
    filter_upwards [tendsto_atTop.1 hNat (t : ℝ)] with n hn
    change (t : ℝ) ≤ (n : ℝ) + 1
    linarith
  have hQTimes : Tendsto (fun n ↦ (⟨later (r n), mem_univ _⟩ : (univ : Set ℝ))) atTop atTop :=
    tendsto_atTop.2 fun t ↦ (tendsto_atTop.1 hR t).mono fun n hn ↦ hn.trans (hLater (r n))
  refine ⟨p, q, fun n ↦ hγ.chronoLT_of_lt (mem_univ _) (mem_univ _)
    ((neg_neg_of_pos (hPos n)).trans ((hPos n).trans_le (hLater (r n)))), ?_, ?_⟩
  · intro L hL
    have hRegion := hStrong.mono (subset_univ L)
    have hReverse : C.reverse.IsStronglyCausalOn L := C.isStronglyCausalOn_reverse_iff.2 hRegion
    exact (hR.eventually (ConeStructure.IsStronglyCausalOn.eventually_notMem hL hReverse hOpp hOppInf)).and
      (hQTimes.eventually (ConeStructure.IsStronglyCausalOn.eventually_notMem hL hRegion hCausal hFuture))
  · intro n δ hδ hFrom hTo
    let ρ (u : ℝ) := γ (1 * u + -r n)
    have hAll : C.IsCausalCurveOn ρ univ := by
      simpa only [preimage_univ] using hCausal.comp_mul_add_of_pos one_pos (-r n)
    have hAllInf : IsPastInextendibleOn ρ univ := by
      simpa only [preimage_univ] using
        (isPastInextendibleIn_comp_mul_add_iff one_pos (b := -r n)).2 hPast
    have hρ := hAll.mono (subset_univ (Iic (0 : ℝ))) ordConnected_Iic
    have hInf : IsPastInextendibleOn ρ (Iic 0) := by
      simpa only [univ_inter] using
        (isPastInextendibleIn_inter_Iic (D := univ) (γ := ρ) (mem_univ (0 : ℝ))).2 hAllInf
    have hAvoid (u : ℝ) (hu : u ∈ Iic (0 : ℝ)) : ρ u ∉ K := by
      intro hHit
      have hBefore : 1 * u + -r n < 0 := by linarith [mem_Iic.1 hu, hPos n]
      exact hAchronal _ hHit _ hZero
        (hγ.chronoLT_of_lt (mem_univ _) (mem_univ _) hBefore)
    exact hawking_penrose_causal_segment_crosses_development hρ hInf hAvoid hδ
      (by simpa only [ρ, mul_zero, zero_add, p] using hFrom.symm)
      (hTo.symm ▸ hDevelop (r n))

/-- Future development tested against past-inextendible timelike half-lines. -/
def hawkingPenroseTimelikeFutureDevelopment (C : ConeStructure I M) (K : Set M) : Set M :=
  {q | ∀ η : ℝ → M, C.IsTimelikeCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
    η 0 = q → ∃ t ∈ Iic (0 : ℝ), η t ∈ K}

/-- The timelike future development of a closed cut is closed under strong causality off the cut.
    A past timelike ray avoiding the cut keeps its avoidance after perturbing its last endpoint. -/
theorem hawking_penrose_isClosed_timelike_development
    {K : Set M} (hK : IsClosed K) (hStrong : C.IsStronglyCausalOn Kᶜ) :
    IsClosed (hawkingPenroseTimelikeFutureDevelopment C K) := by
  classical
  have append {ρ δ : ℝ → M}
      (hρ : C.IsTimelikeCurveOn ρ (Iic 0)) (hInext : IsPastInextendibleOn ρ (Iic 0))
      (hδ : C.IsTimelikeCurveOn δ (Icc 0 1)) (hJoin : ρ 0 = δ 0)
      (hρAvoid : ∀ t ∈ Iic (0 : ℝ), ρ t ∉ K)
      (hδAvoid : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ K) :
      δ 1 ∉ hawkingPenroseTimelikeFutureDevelopment C K := by
    intro hEnd
    let joined := (Iic (0 : ℝ)).piecewise ρ δ
    have hUnion : Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 := by
      ext t
      refine ⟨fun ht ↦ ht.elim (fun hs ↦ (mem_Iic.1 hs).trans zero_le_one) (fun hs ↦ hs.2), ?_⟩
      intro ht
      rcases le_total t 0 with hs | hs
      · exact Or.inl hs
      · exact Or.inr ⟨hs, ht⟩
    have hJoined : C.IsTimelikeCurveOn joined (Iic 1) := by
      rw [← hUnion]
      exact hρ.piecewise hδ subset_rfl (fun _ ht ↦ ht.1) self_mem_Iic
        ⟨le_rfl, zero_le_one⟩ hJoin
    have hJoinedInf : IsPastInextendibleOn joined (Iic 1) := by
      rw [← hUnion]
      exact (isPastInextendibleIn_union_iff (s := Iic (0 : ℝ)) (t := Icc 0 1)
      (fun _ ht ↦ ht.1) self_mem_Iic).2
        (hInext.congr (piecewise_eqOn _ _ _).symm)
    have hShift : (fun u : ℝ ↦ 1 * u + 1) ⁻¹' Iic 1 = Iic 0 := by
      ext u
      simp only [mem_preimage, mem_Iic, one_mul, add_le_iff_nonpos_left]
    have hShiftT := hJoined.comp_mul_add_of_pos one_pos 1
    have hShiftInf := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := 1)).2 hJoinedInf
    rw [hShift] at hShiftT hShiftInf
    have hAt : joined (1 * 0 + 1) = δ 1 := by
      simp only [mul_zero, zero_add]
      exact piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 zero_lt_one)
    obtain ⟨u, hu, hHit⟩ := hEnd _ hShiftT hShiftInf hAt
    let t := 1 * u + 1
    have ht : t ≤ 1 := by dsimp [t]; linarith [mem_Iic.1 hu]
    rcases le_total t 0 with hBefore | hAfter
    · have hEq : joined t = ρ t := piecewise_eq_of_mem _ _ _ (mem_Iic.2 hBefore)
      exact hρAvoid t hBefore (hEq ▸ hHit)
    · exact hδAvoid t ⟨hAfter, ht⟩ ((eqOn_piecewise_Iic hJoin hAfter).symm ▸ hHit)
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.2 fun q hq ↦ ?_)
  change ¬ ∀ η : ℝ → M, C.IsTimelikeCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
    η 0 = q → ∃ t ∈ Iic (0 : ℝ), η t ∈ K at hq
  obtain ⟨η, hNo⟩ := not_forall.mp hq
  obtain ⟨hη, hNo⟩ := Classical.not_imp.mp hNo
  obtain ⟨hInf, hNo⟩ := Classical.not_imp.mp hNo
  obtain ⟨hAt, hNoHit⟩ := Classical.not_imp.mp hNo
  have hAvoid (t : ℝ) (ht : t ≤ 0) : η t ∉ K := fun h ↦ hNoHit ⟨t, ht, h⟩
  have hqK : q ∈ Kᶜ := hAt ▸ hAvoid 0 le_rfl
  obtain ⟨U, hU, _, hUConvex⟩ := C.isStronglyCausalAt_iff.1 (hStrong q hqK)
    Kᶜ (hK.isOpen_compl.mem_nhds hqK)
  have hNear : ∀ᶠ t in 𝓝[<] (0 : ℝ), η t ∈ U := by
    have hTendsto := (hη.continuousOn 0 (self_mem_Iic : (0 : ℝ) ∈ Iic 0)).tendsto.mono_left
      (nhdsWithin_mono 0 Iio_subset_Iic_self)
    rw [hAt] at hTendsto
    exact hTendsto.eventually hU
  obtain ⟨a, haU, ha⟩ := (hNear.and self_mem_nhdsWithin).exists
  have haNeg : a < 0 := ha
  have hBefore : C.ChronoLT (η a) q := by
    rw [← hAt]
    exact hη.chronoLT_of_lt (mem_Iic.2 haNeg.le) self_mem_Iic haNeg
  refine mem_of_superset (inter_mem hU ((C.isOpen_chronoFuture {η a}).mem_nhds
    (C.mem_chronoFuture_singleton.2 hBefore))) ?_
  intro y hy
  obtain ⟨δ, hδ, hFrom, hTo⟩ := C.mem_chronoFuture_singleton.1 hy.2
  have hδAvoid (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : δ s ∉ K :=
    hUConvex δ hδ.isCausalCurveOn (hFrom.symm ▸ haU) (hTo.symm ▸ hy.1) hs
  let ρ (u : ℝ) := η (1 * u + a)
  have hRestrict : Iic (0 : ℝ) ∩ Iic a = Iic a :=
    inter_eq_right.mpr (Iic_subset_Iic.2 haNeg.le)
  have hPriorInf := (isPastInextendibleIn_inter_Iic (D := univ) (γ := η) haNeg.le).2 hInf
  rw [hRestrict] at hPriorInf
  have hPrior := hη.mono (Iic_subset_Iic.2 haNeg.le) ordConnected_Iic
  have hPriorShift : (fun u : ℝ ↦ 1 * u + a) ⁻¹' Iic a = Iic 0 := by
    ext u
    simp only [mem_preimage, mem_Iic, one_mul, add_le_iff_nonpos_left]
  have hρ := hPrior.comp_mul_add_of_pos one_pos a
  have hρInf := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := a)).2 hPriorInf
  rw [hPriorShift] at hρ hρInf
  have hJoin : ρ 0 = δ 0 := by simpa only [ρ, mul_zero, zero_add] using hFrom.symm
  have hρAvoid (t : ℝ) (ht : t ∈ Iic (0 : ℝ)) : ρ t ∉ K :=
    hAvoid _ (by linarith [mem_Iic.1 ht, haNeg])
  exact hTo ▸ append hρ hρInf hδ hJoin hρAvoid hδAvoid

end Coelestis.GeneralRelativity
