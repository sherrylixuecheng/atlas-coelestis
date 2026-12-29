import Coelestis.GeneralRelativity.HawkingPenroseConstrainedMaximizers
import Coelestis.GeneralRelativity.HawkingPenroseEscapingPathLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LengthLimit

/-!
# GR-14 · Upper semicontinuity of lengths on moving path windows

On a fixed compact window of a limit ray with distinct endpoint events,
the original approximating parameter endpoints eventually have positive
width. Normalize the limit window and each moving original window to
the unit interval by increasing affine maps. The change of parameter
between them is continuous, monotone and fixes both endpoints. The
pinned length limit theorem therefore gives the upper bound for the
actual lengths before the possibly singular reparametrizations.

This is the upper comparison needed for the interior-window step of
Minguzzi, arXiv:1709.06494, Theorem 2.70. For the lower comparison, strong causality localizes causal plainness
to the prescribed open set. Timelike collars inside it let a competitor
of strictly greater proper time persist under endpoint perturbations.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap MeasureTheory PseudoRiemannian PseudoInnerProductSpace
open scoped Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "cones" => TimeOrientation.coneStructure o

private theorem normalized_causal_window {γ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hγ : (cones).IsCausalCurveOn γ (Icc a b)) :
    ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
      (∀ u : unitInterval, c u = γ ((b - a) * (u : ℝ) + a)) ∧
      lorentzianLength I (Set.IccExtend zero_le_one c) 0 1 = lorentzianLength I γ a b := by
  let k := b - a
  let χ (t : ℝ) := γ (k * t + a)
  have hk : 0 < k := sub_pos.2 hab
  have hMap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : k * t + a ∈ Icc a b := by
    have hLo := mul_nonneg hk.le ht.1
    have hHi := mul_le_mul_of_nonneg_left ht.2 hk.le
    exact ⟨by linarith, by dsimp [k] at hHi ⊢; linarith⟩
  have hχ : (cones).IsCausalCurveOn χ (Icc 0 1) :=
    (hγ.comp_mul_add_of_pos hk a).mono (fun t ht ↦ hMap t ht) ordConnected_Icc
  let c : C(unitInterval, M) :=
    ⟨(Icc 0 1).domRestrict χ, continuousOn_iff_continuous_domRestrict.1 hχ.continuousOn⟩
  have hEq : EqOn χ (Set.IccExtend zero_le_one c) (Icc 0 1) :=
    fun t ht ↦ by rw [IccExtend_of_mem _ _ ht]; rfl
  have hEnd : k * 1 + a = b := by simp [k]
  have hDiff : ∀ᵐ t ∂volume.restrict (Icc (k * 0 + a) (k * 1 + a)),
      MDifferentiableAt 𝓘(ℝ) I γ t := by
    rw [mul_zero, zero_add, hEnd]
    exact hγ.ae_velocity_mem.mono fun _ h ↦ h.1
  refine ⟨c, hχ.congr hEq, fun _ ↦ rfl, ?_⟩
  rw [← lorentzianLength_congr zero_le_one hEq]
  unfold χ
  rw [lorentzianLength_comp_mul_add hk zero_le_one hDiff, mul_zero, zero_add, hEnd]

private theorem eventually_positive_moving_causal_window
    {c : ℕ → C(unitInterval, M)}
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)}
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b) :
    ∀ᶠ n in atTop, σ n a < σ n b := by
  have hAt (t : Ici (0 : ℝ)) : Tendsto (fun n ↦ c n (σ n t)) atTop (𝓝 (Γ t)) := by
    simpa only [Function.comp_def, ContinuousMap.comp_apply] using
      ((continuous_eval_const t).tendsto Γ).comp hConv
  have hPairs : ∀ᶠ n in atTop, (c n (σ n a), c n (σ n b)) ∈ (Set.diagonal M)ᶜ :=
    ((hAt a).prodMk_nhds (hAt b)).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds (show (Γ a, Γ b) ∈ (Set.diagonal M)ᶜ from hDistinct))
  exact hPairs.mono (fun n hn ↦ lt_of_le_of_ne (hσ n hab) (fun he ↦ hn (congrArg (c n) he)))

/-- An upper bound on the limit-window length gives an eventual strict upper bound on
    the actual proper times of the moving original windows. -/
theorem hawking_penrose_eventually_moving_window_length_lt
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)} (hΓ : (cones).IsCausalCurveOn (IciExtend Γ) (Ici 0))
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b)
    {r : ℝ} (hr : lorentzianLength I (IciExtend Γ) a b < r) :
    ∀ᶠ n in atTop, lorentzianLength I (Set.IccExtend zero_le_one (c n)) (σ n a) (σ n b) < r := by
  classical
  have hWidthEventually := eventually_positive_moving_causal_window hσ hConv hab hDistinct
  obtain ⟨N, hN⟩ := eventually_atTop.1 hWidthEventually
  let index (n : ℕ) := n + N
  let left (n : ℕ) : ℝ := σ (index n) a
  let right (n : ℕ) : ℝ := σ (index n) b
  have hStrict (n : ℕ) : left n < right n := hN _ (Nat.le_add_left N n)
  have hWindow (n : ℕ) : (cones).IsCausalCurveOn
      (Set.IccExtend zero_le_one (c (index n))) (Icc (left n) (right n)) := by
    have hn : (cones).IsCausalCurveOn (Set.IccExtend zero_le_one (c (index n))) (Icc 0 1) := hc (index n)
    exact hn.mono (Icc_subset_Icc (σ (index n) a).2.1 (σ (index n) b).2.2) ordConnected_Icc
  have hNormalized (n : ℕ) := normalized_causal_window o (hStrict n) (hWindow n)
  choose g hg hgTrack hgLength using hNormalized
  have hab' : (a : ℝ) < b := lt_of_le_of_ne hab fun he ↦ hDistinct
    (congrArg Γ (Subtype.ext he))
  let step := (b : ℝ) - a
  have hStep : 0 < step := sub_pos.2 hab'
  have hParam (u : unitInterval) : step * (u : ℝ) + a ∈ Icc (a : ℝ) (b : ℝ) := by
    have hLo := mul_nonneg hStep.le u.2.1
    have hHi := mul_le_mul_of_nonneg_left u.2.2 hStep.le
    exact ⟨by linarith, by dsimp [step] at hHi ⊢; linarith⟩
  let κ : C(unitInterval, Ici (0 : ℝ)) := ⟨fun u ↦ ⟨step * (u : ℝ) + a,
    a.2.trans (hParam u).1⟩, ((continuous_const.mul continuous_subtype_val).add
      continuous_const).subtype_mk _⟩
  have hκ0 : κ 0 = a := by apply Subtype.ext; change step * 0 + a = a; ring
  have hκ1 : κ 1 = b := by apply Subtype.ext; change step * 1 + a = b; dsimp [step]; ring
  have hκMono : Monotone κ := by
    intro x y h
    change step * (x : ℝ) + (a : ℝ) ≤ step * (y : ℝ) + (a : ℝ)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ (y : ℝ) from h) hStep.le) _
  obtain ⟨G, hG, hGTrack, hGLen⟩ := normalized_causal_window o hab'
    (hΓ.mono (fun _ ht ↦ a.2.trans ht.1) ordConnected_Icc)
  have hGComp : G = Γ.comp κ := by
    ext u
    rw [hGTrack u]
    change IciExtend (⇑Γ) (κ u : ℝ) = Γ (κ u)
    exact IciExtend_of_mem _ (κ u).2
  let rescale (n : ℕ) (u : unitInterval) : ℝ :=
    ((σ (index n) (κ u) : ℝ) - left n) / (right n - left n)
  have hRescaleMem (n : ℕ) (u : unitInterval) : rescale n u ∈ Icc (0 : ℝ) 1 := by
    have hL := hσ (index n) (show a ≤ κ u from (hParam u).1)
    have hR := hσ (index n) (show κ u ≤ b from (hParam u).2)
    have hL' : left n ≤ (σ (index n) (κ u) : ℝ) := hL
    have hR' : (σ (index n) (κ u) : ℝ) ≤ right n := hR
    have hPos : 0 < right n - left n := sub_pos.2 (hStrict n)
    refine ⟨div_nonneg (sub_nonneg.2 hL') hPos.le, (div_le_iff₀ hPos).2 ?_⟩
    rw [one_mul]
    exact sub_le_sub_right hR' _
  let ρ (n : ℕ) : C(unitInterval, unitInterval) :=
    ⟨fun t ↦ ⟨rescale n t, hRescaleMem n t⟩,
      (((continuous_subtype_val.comp ((σ (index n)).continuous.comp κ.continuous)).sub
        continuous_const).div_const _).subtype_mk _⟩
  have hρ (n : ℕ) : Monotone (ρ n) ∧ ρ n 0 = 0 ∧ ρ n 1 = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      have hReal : (σ (index n) (κ x) : ℝ) ≤ (σ (index n) (κ y) : ℝ) :=
        hσ _ (hκMono hxy)
      exact div_le_div_of_nonneg_right (sub_le_sub_right hReal _)
        (sub_nonneg.2 (hStrict n).le)
    · apply Subtype.ext
      change rescale n 0 = 0
      simp only [rescale, hκ0, left, sub_self, zero_div]
    · apply Subtype.ext
      change rescale n 1 = 1
      simp only [rescale, hκ1, right]
      exact div_self (sub_ne_zero.2 (hStrict n).ne')
  have hCompare (n : ℕ) : (g n).comp (ρ n) = ((c (index n)).comp (σ (index n))).comp κ := by
    ext u
    simp only [ContinuousMap.comp_apply, hgTrack]
    have hVal : (right n - left n) * ((ρ n u : unitInterval) : ℝ) + left n =
        σ (index n) (κ u) := by
      change (right n - left n) * rescale n u + left n = (σ (index n) (κ u) : ℝ)
      dsimp [rescale]
      field_simp [(sub_ne_zero.2 (hStrict n).ne')]
      <;> ring
    rw [hVal, IccExtend_val]
  have hTrackLimit : Tendsto (fun n ↦ (g n).comp (ρ n)) atTop (𝓝 G) := by
    rw [hGComp]
    exact (((continuous_precomp κ).tendsto Γ).comp
      (hConv.comp (tendsto_add_atTop_nat N))).congr fun n ↦ (hCompare n).symm
  have hBound := o.eventually_lorentzianLength_lt_of_tendsto hg hρ hG hTrackLimit
    (hGLen.symm ▸ hr)
  obtain ⟨L, hL⟩ := eventually_atTop.1 hBound
  refine eventually_atTop.2 ⟨L + N, fun n hn ↦ ?_⟩
  have hm : L ≤ n - N := by omega
  have he := hL (n - N) hm
  rw [hgLength] at he
  simpa only [left, right, index, Nat.sub_add_cancel (by omega : N ≤ n)] using he

private theorem timelike_curve_of_subtypeVal
    {D : ConeStructure I M} {U : TopologicalSpace.Opens M} {δ : ℝ → U} {s : Set ℝ}
    (h : D.IsTimelikeCurveOn (fun t ↦ (δ t : M)) s) :
    (D.restrict U).IsTimelikeCurveOn δ s := by
  change IsPiecewiseConeCurveOn I 1 (fun x : U ↦ ((D.restrict U).timelike.cone x : Set _)) δ s
  rw [D.restrict_timelike U]
  have hiff : ∀ W : Set ℝ, ContMDiffOn 𝓘(ℝ) I 1 (fun t ↦ (δ t : M)) W ↔
      ContMDiffOn 𝓘(ℝ) I 1 δ W :=
    fun W ↦ forall₂_congr fun t _ ↦ ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff δ W t
  have hAmbient : IsPiecewiseConeCurveOn I 1 (fun x : M ↦ (D.timelike.cone x : Set _))
      (fun t ↦ (δ t : M)) s := h
  refine ⟨hAmbient.ordConnected, fun a b hab ↦ ?_, fun a b hab hsub hδ t ht ↦ ?_⟩
  · obtain ⟨hCont, cuts, hCuts⟩ := hAmbient.isPiecewiseContMDiffOn a b hab
    exact ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 hCont, cuts,
      fun u w hu hw hGap ↦ (hiff _).1 (hCuts u w hu hw hGap)⟩
  have hV := hAmbient.velocityWithin_mem a b hab hsub ((hiff _).2 hδ) t ht
  have hVel : (velocityWithin I (fun r ↦ (δ r : M)) (Icc a b) t).2 =
      (velocityWithin I δ (Icc a b) t).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (δ t : M) ↦
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
      (mfderivWithin_subtypeVal_comp δ (Icc a b) t)
  exact hVel ▸ hV

private theorem chronoLT_of_timelike_segment_in_open
    {D : ConeStructure I M} {U : TopologicalSpace.Opens M} {p q : U} {δ : ℝ → M}
    (hδ : D.IsTimelikeCurveOn δ (Icc 0 1)) (hMap : MapsTo δ (Icc 0 1) U)
    (hFrom : δ 0 = p) (hTo : δ 1 = q) :
    (D.restrict U).ChronoLT p q := by
  let lifted (t : ℝ) : U := ⟨δ (projIcc 0 1 zero_le_one t), hMap (projIcc 0 1 zero_le_one t).2⟩
  have hEq : EqOn δ (fun t ↦ (lifted t : M)) (Icc 0 1) := fun t ht ↦ by
    simp only [lifted, projIcc_of_mem _ ht]
  exact ⟨lifted, timelike_curve_of_subtypeVal (D := D) (hδ.congr hEq),
    Subtype.ext ((hEq ⟨le_rfl, zero_le_one⟩).symm.trans hFrom),
    Subtype.ext ((hEq ⟨zero_le_one, le_rfl⟩).symm.trans hTo)⟩

private theorem plain_restrict_of_strong
    [TopologicalSpace.MetrizableSpace M] {D : ConeStructure I M}
    (hPlain : D.IsCausallyPlain) (hStrong : D.IsStronglyCausalOn (univ : Set M))
    (U : TopologicalSpace.Opens M) : (D.restrict U).IsCausallyPlain := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric M
  have key {D' : ConeStructure I M} (hP : D'.IsCausallyPlain)
      (hSC : D'.IsStronglyCausalOn (univ : Set M)) {x y : U}
      (hxy : (D'.restrict U).CausalPrec x y) : y ∈ closure ((D'.restrict U).chronoFuture {x}) := by
    refine (D'.restrict U).mem_closure_chronoFuture_of_forall_nhds (fun p ↦ ?_) hxy
    obtain ⟨V, hV, hVU, hCurves⟩ := D'.isStronglyCausalAt_iff.1 (hSC p (mem_univ _))
      U (U.isOpen.mem_nhds p.2)
    obtain ⟨W, hWV, hW, hpW⟩ := mem_nhds_iff.1 hV
    refine ⟨Subtype.val ⁻¹' W, (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hW.mem_nhds hpW)), ?_⟩
    intro δ hδ hFrom hImage
    have hpq : D'.CausalPrec (p : M) (δ 1 : M) :=
      ConeStructure.CausalPrec.of_restrict ⟨δ, hδ, hFrom, rfl⟩
    have hY := hP.mem_closure_chronoFuture hpq
    have hyW : (δ 1 : M) ∈ W := hImage ⟨zero_le_one, le_rfl⟩
    apply closure_subtype.2
    refine mem_closure_iff_nhds.2 fun V' hV' ↦ ?_
    obtain ⟨z, hz, hChrono⟩ := mem_closure_iff_nhds.1 hY _
      (inter_mem hV' (hW.mem_nhds hyW))
    have hzU := hVU (hWV hz.2)
    obtain ⟨η, hη, hη0, hη1⟩ := D'.mem_chronoFuture_singleton.1 hChrono
    have hηU := hCurves η hη.isCausalCurveOn (hη0.symm ▸ hWV hpW) (hη1.symm ▸ hWV hz.2)
    have hLT : (D'.restrict U).ChronoLT p ⟨z, hzU⟩ :=
      chronoLT_of_timelike_segment_in_open (D := D') hη hηU hη0 hη1
    exact ⟨z, hz.1, ⟨⟨z, hzU⟩, (D'.restrict U).mem_chronoFuture_singleton.2 hLT, rfl⟩⟩
  refine ⟨fun _ _ hpq ↦ key hPlain hStrong hpq, fun p q hpq ↦ ?_⟩
  have hpq' : (D.reverse.restrict U).CausalPrec q p :=
    (D.restrict U).reverse_causalPrec_iff.2 hpq
  have hSCRev : D.reverse.IsStronglyCausalOn (univ : Set M) :=
    D.isStronglyCausalOn_reverse_iff.2 hStrong
  have h' := key hPlain.reverse hSCRev hpq'
  rwa [← D.reverse_restrict U, ConeStructure.reverse_chronoFuture] at h'

private theorem restricted_chronoLT_of_positive_length
    [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {U : TopologicalSpace.Opens M} {p q : U} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : (cones).IsCausalCurveOn γ (Icc a b)) (hMap : MapsTo γ (Icc a b) U)
    (hFrom : γ a = p) (hTo : γ b = q) (hLength : 0 < lorentzianLength I γ a b) :
    ((cones).restrict U).ChronoLT p q := by
  have hP := plain_restrict_of_strong hPlain hStrong U
  let δ (t : ℝ) : U := ⟨γ (projIcc a b hab t), hMap (projIcc a b hab t).2⟩
  have hEq : EqOn γ (fun t ↦ (δ t : M)) (Icc a b) := fun t ht ↦ by
    simp only [δ, projIcc_of_mem _ ht]
  have hδ : ((cones).restrict U).IsCausalCurveOn δ (Icc a b) :=
    ConeStructure.IsCausalCurveOn.of_subtypeVal (hγ.congr hEq)
  have ha : δ a = p := Subtype.ext ((hEq ⟨le_rfl, hab⟩).symm.trans hFrom)
  have hb : δ b = q := Subtype.ext ((hEq ⟨hab, le_rfl⟩).symm.trans hTo)
  by_contra hNo
  apply hLength.ne'
  refine intervalIntegral.integral_zero_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
  filter_upwards [hγ.ae_velocity_mem, ordConnected_Icc.ae_restrict_mem_interior]
    with t ⟨hd, hv⟩ ht
  rw [interior_Icc] at ht
  by_cases hPositive : 0 < pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2
  · obtain ⟨v, hvt, hCausal⟩ := o.mem_coneStructure_cone.1 hv
    have hTimelike : (velocity I γ t).2 ∈ o.timecone (γ t) := by
      rw [o.timecone_eq_of_mem hvt]
      exact ⟨hPositive, hCausal.2⟩
    have hShort := (cones).eventually_chronoLT_of_sub_velocityWithin_mem
      (c := fun _ ↦ γ t) (s := univ) mdifferentiableWithinAt_const hd.mdifferentiableWithinAt rfl (by
        dsimp only
        rw [velocityWithin_const, velocityWithin_univ]
        exact (congrArg (fun w : E ↦ w ∈ (cones).timelike.cone (γ t))
          (sub_zero ((velocity I γ t).2 : E))).mpr (o.timecone_subset_timelike _ hTimelike))
    rw [univ_inter] at hShort
    obtain ⟨V, hV, _, hCurves⟩ := (cones).isStronglyCausalAt_iff.1
      (hStrong (γ t) (mem_univ _)) U (U.isOpen.mem_nhds (hMap (Ioo_subset_Icc_self ht)))
    have hTendsto : Tendsto γ (𝓝[>] t) (𝓝 (γ t)) :=
      (hγ.continuousOn t (Ioo_subset_Icc_self ht)).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)))
    obtain ⟨u, ⟨htu, huV⟩, hu⟩ := ((hShort.and (hTendsto.eventually hV)).and
      (Ioc_mem_nhdsGT ht.2)).exists
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have huIcc : u ∈ Icc a b := ⟨ht.1.le.trans hu.1.le, hu.2⟩
    obtain ⟨η, hη, hη0, hη1⟩ := htu
    have hηU := hCurves η hη.isCausalCurveOn (hη0.symm ▸ mem_of_mem_nhds hV) (hη1.symm ▸ huV)
    have hMid : ((cones).restrict U).ChronoLT (δ t) (δ u) :=
      chronoLT_of_timelike_segment_in_open (D := cones) hη hηU
        (hη0.trans (hEq htIcc)) (hη1.trans (hEq huIcc))
    have hLeft := hδ.causalLE_of_le (left_mem_Icc.2 hab) htIcc ht.1.le
    have hRight := hδ.causalLE_of_le huIcc (right_mem_Icc.2 hab) hu.2
    rw [ha] at hLeft
    rw [hb] at hRight
    exact (hNo ((hLeft.trans_chronoLT hP hMid).trans_causalLE hP hRight)).elim
  exact Real.sqrt_eq_zero_of_nonpos (not_lt.1 hPositive)

/-- A positive length threshold strictly below an interior competitor's length persists
    under small endpoint perturbations, with competitors staying in the same open set. -/
theorem hawking_penrose_interior_competitor_length_lower
    [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {U : TopologicalSpace.Opens M} {c : C(unitInterval, M)} (hc : (cones).IsCausalPath c)
    (hImage : ∀ t, c t ∈ U) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < lorentzianLength I (Set.IccExtend zero_le_one c) 0 1) :
    ∃ P ∈ 𝓝 (c 0), ∃ Q ∈ 𝓝 (c 1), ∀ p ∈ P, ∀ q ∈ Q,
      ∃ δ : C(unitInterval, M), (cones).IsCausalPath δ ∧ δ 0 = p ∧ δ 1 = q ∧
        (∀ t, δ t ∈ U) ∧ r < lorentzianLength I (Set.IccExtend zero_le_one δ) 0 1 := by
  classical
  let γ := Set.IccExtend zero_le_one c
  have hγ : (cones).IsCausalCurveOn γ (Icc 0 1) := hc
  have hMap : MapsTo γ (Icc (0 : ℝ) 1) U := by
    intro u hu
    rw [show γ u = c ⟨u, hu⟩ from IccExtend_of_mem _ _ hu]
    exact hImage _
  let L := lorentzianLength I γ 0
  have hLCont : ContinuousOn L (Icc 0 1) := by
    have hi := hγ.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity
    rw [← uIcc_of_le zero_le_one] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  let gap := (L 1 - r) / 3
  have hGap : 0 < gap := div_pos (sub_pos.2 hr) (by norm_num)
  have hTotal : L 1 = 3 * gap + r := by dsimp [gap]; ring
  have hZero : L 0 = 0 := lorentzianLength_self _ _
  obtain ⟨s, hs, hLs⟩ := intermediate_value_Icc zero_le_one hLCont
    (show gap ∈ Icc (L 0) (L 1) by rw [hZero]; exact ⟨hGap.le, by linarith⟩)
  obtain ⟨t, ht, hLt⟩ := intermediate_value_Icc hs.2 (hLCont.mono (Icc_subset_Icc_left hs.1))
    (show L 1 - gap ∈ Icc (L s) (L 1) by exact ⟨by linarith, by linarith⟩)
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans ht.1, ht.2⟩
  have hMiddle : L s + lorentzianLength I γ s t = L t :=
    (hγ.isLocallyLipschitzCurveOn.mono (Icc_subset_Icc_right ht.2)).lorentzianLength_add hs.1 ht.1
  have hAfter : L t + lorentzianLength I γ t 1 = L 1 :=
    hγ.isLocallyLipschitzCurveOn.lorentzianLength_add htIcc.1 ht.2
  have hMidLong : r < lorentzianLength I γ s t := by linarith
  let x : U := ⟨γ s, hMap hs⟩
  let y : U := ⟨γ t, hMap htIcc⟩
  let p₀ : U := ⟨c 0, hImage 0⟩
  let q₀ : U := ⟨c 1, hImage 1⟩
  have hPrefix : ((cones).restrict U).ChronoLT p₀ x := restricted_chronoLT_of_positive_length o
    hPlain hStrong hs.1 (hγ.mono (Icc_subset_Icc_right hs.2) ordConnected_Icc)
    (hMap.mono_left (Icc_subset_Icc_right hs.2)) (IccExtend_val _ _ 0) rfl (by linarith)
  have hSuffix : ((cones).restrict U).ChronoLT y q₀ := restricted_chronoLT_of_positive_length o
    hPlain hStrong ht.2 (hγ.mono (Icc_subset_Icc_left htIcc.1) ordConnected_Icc)
    (hMap.mono_left (Icc_subset_Icc_left htIcc.1)) rfl (IccExtend_val _ _ 1) (by linarith)
  let P := Subtype.val '' (((cones).restrict U).chronoPast {x})
  let Q := Subtype.val '' (((cones).restrict U).chronoFuture {y})
  have hPOpen : IsOpen P := U.isOpen.isOpenMap_subtypeVal _ (((cones).restrict U).isOpen_chronoPast _)
  have hQOpen : IsOpen Q := U.isOpen.isOpenMap_subtypeVal _ (((cones).restrict U).isOpen_chronoFuture _)
  refine ⟨P, hPOpen.mem_nhds ⟨p₀, ((cones).restrict U).mem_chronoPast_singleton.2 hPrefix, rfl⟩,
    Q, hQOpen.mem_nhds ⟨q₀, ((cones).restrict U).mem_chronoFuture_singleton.2 hSuffix, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨left, hLeft, hLeft0, hLeft1⟩ := ((cones).restrict U).mem_chronoPast_singleton.1 hp
  obtain ⟨right, hRight, hRight0, hRight1⟩ := ((cones).restrict U).mem_chronoFuture_singleton.1 hq
  have hAmbient {η : ℝ → U} (hη : ((cones).restrict U).IsTimelikeCurveOn η (Icc 0 1)) :
      (cones).IsTimelikeCurveOn (fun t ↦ (η t : M)) (Icc 0 1) := by
    exact IsPiecewiseConeCurveOn.subtypeVal
      (S := fun z : M ↦ ((cones).timelike.cone z : Set (TangentSpace I z)))
      (IsPiecewiseConeCurveOn.mono_set hη fun z ↦
        SetLike.coe_subset_coe.2 (((cones).restrict_timelike U).le z))
  let start := s - 1
  let finish := t + 1
  let α (w : ℝ) := (left (1 * w + (1 - s)) : M)
  let β (w : ℝ) := (right (1 * w + -t) : M)
  have hαPre : (fun w : ℝ ↦ 1 * w + (1 - s)) ⁻¹' Icc 0 1 = Icc start s := by
    ext w
    simp only [mem_preimage, one_mul, mem_Icc, start]
    constructor <;> intro hw <;> constructor <;> linarith [hw.1, hw.2]
  have hβPre : (fun w : ℝ ↦ 1 * w + -t) ⁻¹' Icc 0 1 = Icc t finish := by
    ext w
    simp only [mem_preimage, one_mul, mem_Icc, finish]
    constructor <;> intro hw <;> constructor <;> linarith [hw.1, hw.2]
  have hα := (hAmbient hLeft).comp_mul_add_of_pos one_pos (1 - s)
  have hβ := (hAmbient hRight).comp_mul_add_of_pos one_pos (-t)
  rw [hαPre] at hα
  rw [hβPre] at hβ
  have hα0 : α start = p := by
    change (left (1 * (s - 1) + (1 - s)) : M) = p
    rw [show 1 * (s - 1) + (1 - s) = 0 by ring, hLeft0]
  have hαs : α s = γ s := by
    change (left (1 * s + (1 - s)) : M) = γ s
    rw [show 1 * s + (1 - s) = 1 by ring, hLeft1] <;> rfl
  have hβt : β t = γ t := by
    change (right (1 * t + -t) : M) = γ t
    rw [show 1 * t + -t = 0 by ring, hRight0] <;> rfl
  have hβ1 : β finish = q := by
    change (right (1 * (t + 1) + -t) : M) = q
    rw [show 1 * (t + 1) + -t = 1 by ring, hRight1]
  have hStart : start ≤ s := by dsimp [start]; linarith
  have hFinish : t ≤ finish := by dsimp [finish]; linarith
  let splice := (Iic s).piecewise α γ
  let bound := (Iic t).piecewise splice β
  have hαSplice : EqOn α splice (Icc start s) := fun _ hw ↦ (piecewise_eq_of_mem _ _ _ hw.2).symm
  have hγSplice : EqOn γ splice (Icc s t) :=
    (eqOn_piecewise_Iic hαs).mono (fun _ hw ↦ hw.1)
  have hJoin : splice t = β t := (hγSplice ⟨ht.1, le_rfl⟩).symm.trans hβt.symm
  have hSpliceBound : EqOn splice bound (Icc start t) :=
    fun _ hw ↦ (piecewise_eq_of_mem _ _ _ hw.2).symm
  have hαBound := hαSplice.trans (hSpliceBound.mono (Icc_subset_Icc_right ht.1))
  have hγBound := hγSplice.trans (hSpliceBound.mono (Icc_subset_Icc_left hStart))
  have hβBound : EqOn β bound (Icc t finish) :=
    (eqOn_piecewise_Iic hJoin).mono fun _ hw ↦ hw.1
  have hBoundLeft : (cones).IsCausalCurveOn bound (Icc start t) :=
    (hα.isCausalCurveOn.congr hαBound).union_Icc
      ((hγ.mono (Icc_subset_Icc hs.1 ht.2) ordConnected_Icc).congr hγBound)
  have hBound : (cones).IsCausalCurveOn bound (Icc start finish) :=
    hBoundLeft.union_Icc (hβ.isCausalCurveOn.congr hβBound)
  have hBoundMap : MapsTo bound (Icc start finish) U := by
    intro u hu
    rcases le_total u s with hus | hsu
    · rw [← hαBound ⟨hu.1, hus⟩]
      exact (left _).2
    rcases le_total u t with hut | htu
    · rw [← hγBound ⟨hsu, hut⟩]
      exact hMap ⟨hs.1.trans hsu, hut.trans ht.2⟩
    · rw [← hβBound ⟨htu, hu.2⟩]
      exact (right _).2
  have hLengthBound : r < lorentzianLength I bound start finish := by
    rw [← hBound.isLocallyLipschitzCurveOn.lorentzianLength_add (hStart.trans ht.1) hFinish,
      ← hBoundLeft.isLocallyLipschitzCurveOn.lorentzianLength_add hStart ht.1,
      ← lorentzianLength_congr ht.1 hγBound]
    linarith [lorentzianLength_nonneg (I := I) bound hStart, lorentzianLength_nonneg (I := I) bound hFinish]
  have hBoundsStrict : start < finish := by dsimp [start, finish]; linarith [ht.1]
  obtain ⟨δ, hδ, hTrack, hδLength⟩ := normalized_causal_window o hBoundsStrict hBound
  have hEnd : (finish - start) * 1 + start = finish := by ring
  refine ⟨δ, hδ, ?_, ?_, ?_, hδLength.symm ▸ hLengthBound⟩
  · rw [hTrack 0, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add,
      ← hαBound ⟨le_rfl, hStart⟩, hα0]
  · rw [hTrack 1, show ((1 : unitInterval) : ℝ) = 1 from rfl, hEnd,
      ← hβBound ⟨hFinish, le_rfl⟩, hβ1]
  · intro u
    rw [hTrack u]
    have hPos := hBoundsStrict.le
    have hLo := mul_nonneg (sub_nonneg.2 hPos) u.2.1
    have hHi := mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.2 hPos)
    exact hBoundMap ⟨by linarith, by linarith⟩

private theorem unit_path_on_window {c : C(unitInterval, M)} (hc : (cones).IsCausalPath c)
    {a b : ℝ} (hab : a < b) :
    ∃ γ : ℝ → M, (cones).IsCausalCurveOn γ (Icc a b) ∧ γ a = c 0 ∧ γ b = c 1 ∧
      (∀ t ∈ Icc a b, γ t ∈ range c) ∧
      lorentzianLength I γ a b = lorentzianLength I (Set.IccExtend zero_le_one c) 0 1 := by
  let k := (b - a)⁻¹
  let d := -(k * a)
  let f (t : ℝ) := k * t + d
  have hDiffPos : 0 < b - a := sub_pos.2 hab
  have hk : 0 < k := inv_pos.2 hDiffPos
  have hAtA : f a = 0 := by simp [f, d]
  have hAtB : f b = 1 := by
    change k * b + -(k * a) = 1
    rw [← sub_eq_add_neg, ← mul_sub]
    exact inv_mul_cancel₀ hDiffPos.ne'
  have hAff : Monotone f := fun x y h ↦ add_le_add_left (mul_le_mul_of_nonneg_left h hk.le) _
  have hMap (t : ℝ) (ht : t ∈ Icc a b) : f t ∈ Icc (0 : ℝ) 1 :=
    ⟨hAtA ▸ hAff ht.1, hAtB ▸ hAff ht.2⟩
  let γ (t : ℝ) := Set.IccExtend zero_le_one c (f t)
  have hCurve : (cones).IsCausalCurveOn (Set.IccExtend zero_le_one c) (Icc 0 1) := hc
  have hγ : (cones).IsCausalCurveOn γ (Icc a b) :=
    (hCurve.comp_mul_add_of_pos hk d).mono (fun t ht ↦ hMap t ht) ordConnected_Icc
  have hDiff : ∀ᵐ t ∂volume.restrict (Icc (f a) (f b)),
      MDifferentiableAt 𝓘(ℝ) I (Set.IccExtend zero_le_one c) t := by
    rw [hAtA, hAtB]
    exact hCurve.ae_velocity_mem.mono fun _ h ↦ h.1
  refine ⟨γ, hγ, ?_, ?_, fun t ht ↦ ⟨⟨f t, hMap t ht⟩, ?_⟩, ?_⟩
  · change Set.IccExtend zero_le_one c (f a) = c 0
    rw [hAtA]
    exact IccExtend_val _ _ 0
  · change Set.IccExtend zero_le_one c (f b) = c 1
    rw [hAtB]
    exact IccExtend_val _ _ 1
  · exact (IccExtend_of_mem _ _ (hMap t ht)).symm
  · change lorentzianLength I (fun t ↦ Set.IccExtend zero_le_one c (k * t + d)) a b = _
    have he := lorentzianLength_comp_mul_add hk hab.le hDiff
    change _ = lorentzianLength I (Set.IccExtend zero_le_one c) (f a) (f b) at he
    rwa [hAtA, hAtB] at he

/-- Any fixed half-window with distinct endpoints of a limit of constrained maximizing paths
    is ambient maximizing when the constraints eventually contain every fixed compact set. -/
theorem hawking_penrose_half_window_maximizes_in_ambient_limit
    [SigmaCompactSpace M] [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {D : ℕ → Set M} (hExhaust : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, L ⊆ D n)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    (hImage : ∀ n t, c n t ∈ D n)
    (hMax : ∀ n, ENNReal.ofReal (lorentzianLength I (Set.IccExtend zero_le_one (c n)) 0 1) =
      hawkingPenroseConstrainedTimeSeparation o (D n) (c n 0) (c n 1))
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)} (hΓ : (cones).IsCausalCurveOn (IciExtend Γ) (Ici 0))
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b)
    {γ : ℝ → M} (hγ : (cones).IsCausalCurveOn γ (Icc (a : ℝ) (b : ℝ)))
    (hFrom : γ a = Γ a) (hTo : γ b = Γ b) :
    lorentzianLength I γ a b ≤ lorentzianLength I (IciExtend Γ) a b := by
  classical
  by_contra hNo
  have hShort : lorentzianLength I (IciExtend Γ) a b < lorentzianLength I γ a b := lt_of_not_ge hNo
  let r := (lorentzianLength I (IciExtend Γ) a b + lorentzianLength I γ a b) / 2
  have hrLo : lorentzianLength I (IciExtend Γ) a b < r := by dsimp [r]; linarith
  have hrHi : r < lorentzianLength I γ a b := by dsimp [r]; linarith
  have hr₀ : 0 ≤ r := (lorentzianLength_nonneg _ hab).trans hrLo.le
  have hab' : (a : ℝ) < b := lt_of_le_of_ne hab fun he ↦ hDistinct (congrArg Γ (Subtype.ext he))
  obtain ⟨v, hv, hTrack, hLength⟩ := normalized_causal_window o hab' hγ
  have hv0 : v 0 = Γ a := by
    rw [hTrack 0, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add, hFrom]
  have hv1 : v 1 = Γ b := by
    rw [hTrack 1, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      show ((b : ℝ) - a) * 1 + a = b by ring, hTo]
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hLRange⟩ := exists_compact_superset (isCompact_range v.continuous)
  let U : TopologicalSpace.Opens M := ⟨interior L, isOpen_interior⟩
  obtain ⟨P, hP, Q, hQ, hPerturb⟩ := hawking_penrose_interior_competitor_length_lower
    o hPlain hStrong (U := U) hv (fun u ↦ hLRange (mem_range_self u)) hr₀ (hLength.symm ▸ hrHi)
  have hAt (s : Ici (0 : ℝ)) : Tendsto (fun n ↦ c n (σ n s)) atTop (𝓝 (Γ s)) := by
    simpa only [Function.comp_def, ContinuousMap.comp_apply] using
      ((continuous_eval_const s).tendsto Γ).comp hConv
  have hFromNear := (hAt a).eventually (hv0 ▸ hP)
  have hToNear := (hAt b).eventually (hv1 ▸ hQ)
  have hWidth := eventually_positive_moving_causal_window hσ hConv hab hDistinct
  have hUpper := hawking_penrose_eventually_moving_window_length_lt o hc hσ hΓ hConv hab hDistinct hrLo
  have hBad : ∀ᶠ (n : ℕ) in atTop, False := by
    filter_upwards [hFromNear, hToNear, hWidth, hUpper, hExhaust L hL] with n hnP hnQ hnWidth hnUpper hnL
    obtain ⟨δ, hδ, hδ0, hδ1, hδU, hδLong⟩ := hPerturb _ hnP _ hnQ
    obtain ⟨ζ, hζ, hζ0, hζ1, hζImage, hζLength⟩ := unit_path_on_window o hδ hnWidth
    let g := Set.IccExtend zero_le_one (c n)
    have hg : (cones).IsCausalCurveOn g (Icc 0 1) := hc n
    have hgK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ D n := by
      rw [show g t = c n ⟨t, ht⟩ from IccExtend_of_mem _ _ ht]
      exact hImage n _
    have hRealMax (w : ℝ → M) (hw : (cones).IsCausalCurveOn w (Icc 0 1))
        (hwK : MapsTo w (Icc 0 1) (D n)) (hw0 : w 0 = g 0) (hw1 : w 1 = g 1) :
        lorentzianLength I w 0 1 ≤ lorentzianLength I g 0 1 := by
      obtain ⟨f, hf, hfTrack, hfLength⟩ := normalized_causal_window o zero_lt_one hw
      have hEq (u : unitInterval) : f u = w u := by simpa only [sub_zero, one_mul, add_zero] using hfTrack u
      have hf0 : f 0 = c n 0 := (hEq 0).trans (hw0.trans (IccExtend_val _ _ 0))
      have hf1 : f 1 = c n 1 := (hEq 1).trans (hw1.trans (IccExtend_val _ _ 1))
      have hVal : ENNReal.ofReal (lorentzianLength I (Set.IccExtend zero_le_one f) 0 1) ≤
          hawkingPenroseConstrainedTimeSeparation o (D n) (c n 0) (c n 1) :=
        le_sSup ⟨f, hf, hf0, hf1, fun u ↦ (hEq u).symm ▸ hwK u.2, rfl⟩
      rw [hfLength, ← hMax n] at hVal
      exact (ENNReal.ofReal_le_ofReal_iff (lorentzianLength_nonneg _ zero_le_one)).1 hVal
    have hζK : MapsTo ζ (Icc (σ n a : ℝ) (σ n b : ℝ)) (D n) := by
      intro t ht
      obtain ⟨u, hu⟩ := hζImage t ht
      rw [← hu]
      exact hnL (interior_subset (hδU u))
    have hReplacement := hawking_penrose_constrained_maximizer_subwindow o
      (σ n a).2.1 hnWidth.le (σ n b).2.2 hg hgK hRealMax hζ hζK
      (hζ0.trans (hδ0.trans (IccExtend_val _ _ _).symm))
      (hζ1.trans (hδ1.trans (IccExtend_val _ _ _).symm))
    rw [hζLength] at hReplacement
    exact (lt_irrefl r) ((hδLong.trans_le hReplacement).trans hnUpper)
  exact hBad.exists.elim fun _ h ↦ h

/-- The limit of the original constrained maximizing paths maximizes on every finite
    ambient window. A translation sends each left endpoint to the origin of a half-line,
    allowing a single comparison for windows on either side of, or across, the mark. -/
theorem hawking_penrose_all_windows_maximize_in_ambient_limit
    [SigmaCompactSpace M] [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {D : ℕ → Set M} (hExhaust : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, L ⊆ D n)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    (hImage : ∀ n t, c n t ∈ D n)
    (hMax : ∀ n, ENNReal.ofReal (lorentzianLength I (Set.IccExtend zero_le_one (c n)) 0 1) =
      hawkingPenroseConstrainedTimeSeparation o (D n) (c n 0) (c n 1))
    {θ : ℕ → C(ℝ, unitInterval)} (hθ : ∀ n, Monotone (θ n))
    {Γ : C(ℝ, M)} (hΓ : (cones).IsCausalCurveOn Γ univ)
    (hConv : Tendsto (fun n ↦ (c n).comp (θ n)) atTop (𝓝 Γ)) :
    ∀ a b : ℝ, a ≤ b →
      ENNReal.ofReal (lorentzianLength I Γ a b) = o.timeSeparation (Γ a) (Γ b) := by
  have hStrict (a b : ℝ) (hab : a < b) :
      ENNReal.ofReal (lorentzianLength I Γ a b) = o.timeSeparation (Γ a) (Γ b) := by
    let τ : C(Ici (0 : ℝ), ℝ) :=
      ⟨fun t ↦ (t : ℝ) + a, continuous_subtype_val.add continuous_const⟩
    let G := Γ.comp τ
    let σ (n : ℕ) := (θ n).comp τ
    let r : Ici (0 : ℝ) := ⟨b - a, sub_nonneg.2 hab.le⟩
    have hσ (n : ℕ) : Monotone (σ n) :=
      (hθ n).comp (fun s t h ↦ by
        change (s : ℝ) + a ≤ (t : ℝ) + a
        exact add_le_add_left (show (s : ℝ) ≤ (t : ℝ) from h) a)
    have hConvergence : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 G) := by
      exact ((ContinuousMap.continuous_precomp τ).tendsto Γ).comp hConv
    have hGAt (t : ℝ) (ht : t ∈ Ici 0) : IciExtend G t = Γ (t + a) :=
      IciExtend_of_mem _ ht
    have hG : (cones).IsCausalCurveOn (IciExtend G) (Ici 0) := by
      have hShift := hΓ.comp_mul_add_of_pos one_pos a
      simp only [one_mul, preimage_univ] at hShift
      exact (hShift.mono (subset_univ _) ordConnected_Ici).congr fun t ht ↦ (hGAt t ht).symm
    have hG0 : G ⟨0, self_mem_Ici⟩ = Γ a := by change Γ (0 + a) = _; rw [zero_add]
    have hGr : G r = Γ b := by change Γ (b - a + a) = _; rw [sub_add_cancel]
    have hDistinct : G ⟨0, self_mem_Ici⟩ ≠ G r := by
      rw [hG0, hGr]
      intro he
      have hPrec := hΓ.causalPrec_of_lt (mem_univ a) (mem_univ b) hab
      rw [← he] at hPrec
      exact hStrong.isCausal (Γ a) hPrec
    have hr : (0 : ℝ) ≤ (r : ℝ) := r.2
    have hShiftLength {ζ : ℝ → M} (hζ : (cones).IsCausalCurveOn ζ (Icc a b)) :
        lorentzianLength I (fun t ↦ ζ (t + a)) 0 r = lorentzianLength I ζ a b := by
      have hEnd : (r : ℝ) + a = b := sub_add_cancel b a
      have hDiff : ∀ᵐ t ∂volume.restrict (Icc (1 * 0 + a) (1 * (r : ℝ) + a)),
          MDifferentiableAt 𝓘(ℝ) I ζ t := by
        rw [mul_zero, zero_add, one_mul, hEnd]
        exact hζ.ae_velocity_mem.mono fun _ ht ↦ ht.1
      simpa only [one_mul, zero_add, hEnd] using lorentzianLength_comp_mul_add one_pos hr hDiff
    have hSegment := hΓ.mono (subset_univ (Icc a b)) ordConnected_Icc
    have hLimitLength : lorentzianLength I (IciExtend G) 0 r = lorentzianLength I Γ a b := by
      rw [← lorentzianLength_congr hr
        (fun t ht ↦ (hGAt t ht.1).symm : EqOn (fun t ↦ Γ (t + a)) (IciExtend G) (Icc 0 r))]
      exact hShiftLength hSegment
    refine le_antisymm (o.lorentzianLength_le_timeSeparation hab.le hSegment) (le_of_not_gt ?_)
    intro hLong
    obtain ⟨γ, hγ, hFrom, hTo, hLong⟩ := o.lt_timeSeparation_iff.1 hLong
    obtain ⟨v, hv, hvTrack, hvLen⟩ := normalized_causal_window o zero_lt_one hγ
    obtain ⟨ζ, hζ, hζ0, hζ1, _, hζLen⟩ := unit_path_on_window o hv hab
    have hζStart : ζ a = Γ a := by
      rw [hζ0, hvTrack 0, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add]
      exact hFrom
    have hζEnd : ζ b = Γ b := by
      rw [hζ1, hvTrack 1, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_zero, mul_one, add_zero]
      exact hTo
    let z (t : ℝ) := ζ (t + a)
    have hz : (cones).IsCausalCurveOn z (Icc (0 : ℝ) r) := by
      have hShift := hζ.comp_mul_add_of_pos one_pos a
      simp only [one_mul] at hShift
      apply hShift.mono _ ordConnected_Icc
      intro t ht
      change t + a ∈ Icc a b
      exact ⟨by linarith [ht.1], by linarith [ht.2, show (r : ℝ) = b - a from rfl]⟩
    have hzStart : z 0 = G ⟨0, self_mem_Ici⟩ := by
      change ζ (0 + a) = _
      rw [zero_add, hζStart, hG0]
    have hzEnd : z r = G r := by
      change ζ ((r : ℝ) + a) = _
      rw [show (r : ℝ) + a = b from sub_add_cancel b a, hζEnd, hGr]
    have hComparison := hawking_penrose_half_window_maximizes_in_ambient_limit
      o hPlain hStrong hExhaust hc hImage hMax hσ hG hConvergence
      (show (⟨0, self_mem_Ici⟩ : Ici (0 : ℝ)) ≤ r from hr) hDistinct hz hzStart hzEnd
    change lorentzianLength I (fun t ↦ ζ (t + a)) 0 r ≤
      lorentzianLength I (IciExtend G) 0 r at hComparison
    rw [hShiftLength hζ, hLimitLength, hζLen, hvLen] at hComparison
    exact hLong.not_ge (ENNReal.ofReal_le_ofReal hComparison)
  intro a b hab
  rcases hab.lt_or_eq with hlt | rfl
  · exact hStrict a b hlt
  · have hlt : a < a + 1 := lt_add_of_pos_right a zero_lt_one
    exact o.lorentzianLength_eq_timeSeparation_of_subset
      (hΓ.mono (subset_univ (Icc a (a + 1))) ordConnected_Icc)
      (hStrict a (a + 1) hlt) le_rfl le_rfl hlt.le

end Coelestis.GeneralRelativity
