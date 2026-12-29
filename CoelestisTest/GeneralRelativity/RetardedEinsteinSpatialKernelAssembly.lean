import Coelestis.GeneralRelativity.RetardedEinsteinSpatialKernelAssembly
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # GR-09 · Exterior vacuum and nonzero compact-stress responses -/

set_option autoImplicit false

open Coelestis.GeneralRelativity GeneralRelativity.Metrics.Linearized
  GeneralRelativity.CoordinateMetric GeneralRelativity.Metrics.Conformal
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix realLorentzTensor MeasureTheory
open Set Filter
open scoped ContDiff Topology

private noncomputable def sourceBall : Set (Space 3) := Metric.closedBall 0 1

private noncomputable def observer : Space 3 := (2 : ℝ) • (Space.basis 0 : Space 3)

private lemma observer_norm : ‖observer‖ = 2 := by
  rw [observer, norm_smul, Space.basis.norm_eq_one]
  norm_num

private lemma exterior : observer ∉ sourceBall := by
  rw [sourceBall, Metric.mem_closedBall, dist_zero_right, observer_norm]
  norm_num

set_option maxHeartbeats 600000 in
/-- A genuine positive-radius enclosing ball with an exterior observer.
The compact vacuum stress gives a native Lorenz-gauge perturbation with
zero trace-reversed response at an exterior event. -/
example : ∃ P : MetricPerturbation 3, (∀ p j, IsLorenzGauge P p j) ∧
    ∀ i j, P.traceReversed.hComp ((coordinates 3).symm (1, observer)) i j = 0 := by
  let T : SpaceTime 3 → ℝT[3, .down, .down] := 0
  have hComponent (i j : Fin 1 ⊕ Fin 3) :
      linearizedStressComponent T i j = fun _ => 0 := by
    funext p
    simp [linearizedStressComponent, T]
  have hSmooth (i j : Fin 1 ⊕ Fin 3) : ContDiff ℝ ∞ (linearizedStressComponent T i j) := by
    rw [hComponent]
    exact contDiff_const
  have hSymm (i j : Fin 1 ⊕ Fin 3) (p : SpaceTime 3) :
      linearizedStressComponent T i j p = linearizedStressComponent T j i p := by
    rw [hComponent, hComponent]
  have hCompact : HasCompactSupport T := HasCompactSupport.zero
  have hConserved (j : Fin 1 ⊕ Fin 3) (p : SpaceTime 3) :
      ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) p = 0 := by
    simp [hComponent, SpaceTime.deriv]
  obtain ⟨P, _, _, _, hLorenz, _, _, hKernel, _⟩ :=
    retarded_linearizedEinstein_spatial_kernel_exterior 1 T hSmooth hSymm hCompact
      hConserved sourceBall (isCompact_closedBall _ _) (by intros; rfl)
  refine ⟨P, hLorenz, ?_⟩
  intro i j
  simpa [hComponent] using (hKernel 1 observer exterior i j).2

private abbrev X := SpaceTime 3
private abbrev I := Fin 1 ⊕ Fin 3
private def τ : I := Sum.inl 0
private def a : I := Sum.inr 0

private noncomputable def timeBump : ContDiffBump (0 : ℝ) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private noncomputable def spaceBump : ContDiffBump (0 : Space 3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def timeProfile (s : ℝ) : ℝ := (s ^ 2 / 2) * timeBump s

private noncomputable def D (v : Space 3 → ℝ) (y : Space 3) : ℝ :=
  fderiv ℝ v y (Space.basis 0)

private noncomputable def profile (u : ℝ → ℝ) (v : Space 3 → ℝ) (p : X) : ℝ :=
  u (coordinates 3 p).1 * v (coordinates 3 p).2

private lemma profile_smooth {u : ℝ → ℝ} {v : Space 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (profile u v) :=
  ((hu.comp contDiff_fst).mul (hv.comp contDiff_snd)).comp (coordinates 3).contDiff

private lemma profile_deriv {u : ℝ → ℝ} {v : Space 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : I) (p : X) :
    ∂_ i (profile u v) p =
      fderiv ℝ u (coordinates 3 p).1 (coordinates 3 (Lorentz.Vector.basis i)).1 *
        v (coordinates 3 p).2 +
      u (coordinates 3 p).1 *
        fderiv ℝ v (coordinates 3 p).2 (coordinates 3 (Lorentz.Vector.basis i)).2 := by
  let e := coordinates 3
  let A : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Space 3)).comp e.toContinuousLinearMap
  let B : X →L[ℝ] Space 3 := (ContinuousLinearMap.snd ℝ ℝ (Space 3)).comp e.toContinuousLinearMap
  have hA : HasFDerivAt (fun q : X => u (A q))
      ((fderiv ℝ u (A p)).comp A) p :=
    ((hu.differentiable (by simp) (A p)).hasFDerivAt.comp p A.hasFDerivAt)
  have hB : HasFDerivAt (fun q : X => v (B q))
      ((fderiv ℝ v (B p)).comp B) p :=
    ((hv.differentiable (by simp) (B p)).hasFDerivAt.comp p B.hasFDerivAt)
  have hAB := hA.mul hB
  rw [SpaceTime.deriv_eq]
  change fderiv ℝ ((fun q : X => u (A q)) * fun q => v (B q)) p (Lorentz.Vector.basis i) = _
  rw [hAB.fderiv]
  simp [ContinuousLinearMap.comp_apply, A, B, e, smul_eq_mul, mul_comm, add_comm]

private lemma profile_time {u : ℝ → ℝ} {v : Space 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (p : X) :
    ∂_ τ (profile u v) p = profile (deriv u) v p := by
  rw [profile_deriv hu hv]
  simp [τ, coordinates_basis_time, profile]

private lemma profile_space {u : ℝ → ℝ} {v : Space 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (p : X) :
    ∂_ a (profile u v) p = profile u (D v) p := by
  rw [profile_deriv hu hv]
  simp [a, coordinates_basis_space, D, profile]

private lemma smooth_timeProfile : ContDiff ℝ ∞ timeProfile :=
  (((contDiff_id.pow 2).div_const 2).mul timeBump.contDiff)

private lemma smooth_D {v : Space 3 → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (D v) :=
  (contDiff_infty_iff_fderiv.1 hv).2.clm_apply contDiff_const

private noncomputable def compactStressComponent (i j : I) : X → ℝ :=
  if i = τ then
    if j = τ then profile timeProfile (D (D spaceBump))
    else if j = a then profile (deriv timeProfile) (D spaceBump) else 0
  else if i = a then
    if j = τ then profile (deriv timeProfile) (D spaceBump)
    else if j = a then profile (deriv (deriv timeProfile)) spaceBump else 0
  else 0

private noncomputable def compactStress (p : X) : ℝT[3, .down, .down] :=
  covTensorOfComp (fun i j => compactStressComponent i j p)

private lemma compact_component (i j : I) :
    linearizedStressComponent compactStress i j = compactStressComponent i j := by
  funext p
  simp [linearizedStressComponent, compactStress]

private lemma compact_component_smooth (i j : I) :
    ContDiff ℝ ∞ (linearizedStressComponent compactStress i j) := by
  rw [compact_component]
  have ht1 : ContDiff ℝ ∞ (deriv timeProfile) := smooth_timeProfile.deriv'
  have ht2 : ContDiff ℝ ∞ (deriv (deriv timeProfile)) := ht1.deriv'
  have hs1 := smooth_D (v := (spaceBump : Space 3 → ℝ)) spaceBump.contDiff
  have hs2 := smooth_D hs1
  unfold compactStressComponent
  split_ifs
  all_goals first
    | exact profile_smooth smooth_timeProfile hs2
    | exact profile_smooth ht1 hs1
    | exact profile_smooth ht2 spaceBump.contDiff
    | exact contDiff_const

private lemma compact_component_symm (i j : I) (p : X) :
    linearizedStressComponent compactStress i j p = linearizedStressComponent compactStress j i p := by
  rw [compact_component, compact_component]
  by_cases hi0 : i = τ <;> by_cases hi1 : i = a <;>
    by_cases hj0 : j = τ <;> by_cases hj1 : j = a <;>
    simp [compactStressComponent, hi0, hi1, hj0, hj1]

private lemma D_support (v : Space 3 → ℝ) : tsupport (D v) ⊆ tsupport v :=
  tsupport_fderiv_apply_subset ℝ (Space.basis 0)

private lemma compactStress_support_zero (p : X)
    (h : (coordinates 3 p).1 ∉ tsupport timeProfile ∨
      (coordinates 3 p).2 ∉ tsupport (spaceBump : Space 3 → ℝ)) :
    compactStress p = 0 := by
  have h00 : profile timeProfile (D (D spaceBump)) p = 0 := by
    rcases h with ht | hy
    · simp [profile, image_eq_zero_of_notMem_tsupport ht]
    · have hz := image_eq_zero_of_notMem_tsupport
        (f := D (D spaceBump)) (fun hh => hy (D_support _ (D_support _ hh)))
      simp [profile, hz]
  have h0a : profile (deriv timeProfile) (D spaceBump) p = 0 := by
    rcases h with ht | hy
    · have hz := image_eq_zero_of_notMem_tsupport
        (f := deriv timeProfile) (fun hh => ht (tsupport_deriv_subset hh))
      simp [profile, hz]
    · have hz := image_eq_zero_of_notMem_tsupport
        (f := D spaceBump) (fun hh => hy (D_support _ hh))
      simp [profile, hz]
  have haa : profile (deriv (deriv timeProfile)) spaceBump p = 0 := by
    rcases h with ht | hy
    · have hz := image_eq_zero_of_notMem_tsupport
        (f := deriv (deriv timeProfile)) (fun hh => ht (tsupport_deriv_subset (tsupport_deriv_subset hh)))
      simp [profile, hz]
    · simp [profile, image_eq_zero_of_notMem_tsupport hy]
  have hMat : (fun i j => compactStressComponent i j p) = fun _ _ => 0 := by
    funext i j
    unfold compactStressComponent
    split_ifs <;> simp_all
  change covTensorOfComp (fun i j => compactStressComponent i j p) = 0
  rw [hMat]
  simp [covTensorOfComp]

private lemma compactStress_compact : HasCompactSupport compactStress := by
  have ht : HasCompactSupport timeProfile := timeBump.hasCompactSupport.mul_left
  have hc : IsCompact ((coordinates 3).symm ''
      (tsupport timeProfile ×ˢ tsupport (spaceBump : Space 3 → ℝ))) :=
    (ht.prod spaceBump.hasCompactSupport).image (coordinates 3).symm.continuous
  refine HasCompactSupport.intro hc fun p hp => compactStress_support_zero p ?_
  by_contra! hin
  exact hp ⟨coordinates 3 p, hin, (coordinates 3).symm_apply_apply p⟩

private lemma compactStress_off (s : ℝ) (y : Space 3) (hy : y ∉ sourceBall) :
    compactStress ((coordinates 3).symm (s, y)) = 0 := by
  apply compactStress_support_zero
  right
  rw [ContinuousLinearEquiv.apply_symm_apply, spaceBump.tsupport_eq]
  exact hy

private lemma compactStress_conserved (j : I) (p : X) :
    ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent compactStress i j) p = 0 := by
  have hNe : τ ≠ a := by decide
  have hDiag0 : (η τ τ : ℝ) = 1 := minkowskiMatrix.inl_0_inl_0
  have hDiag1 : (η a a : ℝ) = -1 := minkowskiMatrix.inr_i_inr_i _
  have ht1 : ContDiff ℝ ∞ (deriv timeProfile) := smooth_timeProfile.deriv'
  have hs1 := smooth_D (v := (spaceBump : Space 3 → ℝ)) spaceBump.contDiff
  have hs2 := smooth_D hs1
  have hPair :
      ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent compactStress i j) p =
        (η τ τ : ℝ) * ∂_ τ (linearizedStressComponent compactStress τ j) p +
        (η a a : ℝ) * ∂_ a (linearizedStressComponent compactStress a j) p := by
    let term (i : I) := (η i i : ℝ) * ∂_ i (linearizedStressComponent compactStress i j) p
    change (∑ i, term i) = term τ + term a
    calc
      (∑ i, term i) = ∑ i ∈ ({τ, a} : Finset I), term i := by
        apply (Finset.sum_subset (Finset.subset_univ ({τ, a} : Finset I)) ?_).symm
        intro i _ hi
        have hi0 : i ≠ τ := fun h => hi (by simp [h])
        have hi1 : i ≠ a := fun h => hi (by simp [h])
        dsimp [term]
        rw [compact_component]
        have hZero : compactStressComponent i j = 0 := by simp [compactStressComponent, hi0, hi1]
        rw [hZero]
        simp [SpaceTime.deriv_eq]
      _ = term τ + term a := Finset.sum_pair hNe
  rw [hPair, hDiag0, hDiag1, compact_component, compact_component]
  by_cases hj0 : j = τ
  · subst j
    simp only [compactStressComponent, Ne.symm hNe, ↓reduceIte, one_mul, neg_one_mul]
    rw [profile_time smooth_timeProfile hs2, profile_space ht1 hs1]
    ring
  by_cases hj1 : j = a
  · subst j
    simp only [compactStressComponent, Ne.symm hNe, ↓reduceIte, one_mul, neg_one_mul]
    rw [profile_time ht1 hs1, profile_space (ht1.deriv') spaceBump.contDiff]
    ring
  simp [compactStressComponent, Ne.symm hNe, hj0, hj1, SpaceTime.deriv_eq]

private lemma timeProfile_second_eq_one {s : ℝ} (hs : |s| < 2) :
    deriv (deriv timeProfile) s = 1 := by
  have hOne (v : ℝ) (hv : |v| < 2) : timeProfile v = v ^ 2 / 2 := by
    have hBall : v ∈ Metric.closedBall (0 : ℝ) timeBump.rIn := by
      simpa [timeBump, Metric.mem_closedBall, Real.dist_eq] using hv.le
    simp [timeProfile, timeBump.one_of_mem_closedBall hBall]
  have hNhds {v : ℝ} (hv : |v| < 2) : {z : ℝ | |z| < 2} ∈ 𝓝 v :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hv
  have hFirst (v : ℝ) (hv : |v| < 2) : deriv timeProfile v = v := by
    have hEq : timeProfile =ᶠ[𝓝 v] (fun z : ℝ => z ^ 2 / 2) := by
      filter_upwards [hNhds hv] with z hz
      exact hOne z hz
    have hD : deriv (fun z : ℝ => z ^ 2 / 2) v = 2 * v ^ (2 - 1 : ℕ) * 1 / 2 := by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat] using (((hasDerivAt_id v).pow 2).div_const 2).deriv
    rw [hEq.deriv_eq, hD]
    ring
  have hEq : deriv timeProfile =ᶠ[𝓝 s] (fun z : ℝ => z) := by
    filter_upwards [hNhds hs] with z hz
    exact hFirst z hz
  rw [hEq.deriv_eq]
  exact (hasDerivAt_id' s).deriv


private lemma spaceBump_zero_off (y : Space 3) (hy : y ∉ sourceBall) : spaceBump y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rw [spaceBump.tsupport_eq]
  exact hy

private lemma compact_sample (y : Space 3) :
    linearizedStressComponent compactStress a a
      ((coordinates 3).symm (2 - ‖y - observer‖, y)) = spaceBump y := by
  by_cases hy : y ∈ sourceBall
  · have hRadius : ‖y‖ ≤ 1 := by
      simpa [sourceBall, Metric.mem_closedBall, dist_zero_right] using hy
    have hDelay := abs_norm_sub_norm_le (y - observer) (-observer)
    have hSub : y - observer - -observer = y := by abel
    rw [hSub, norm_neg, observer_norm, abs_sub_comm] at hDelay
    have hTime := timeProfile_second_eq_one (lt_of_le_of_lt (hDelay.trans hRadius) (by norm_num))
    have hNe : a ≠ τ := by decide
    rw [compact_component]
    simp only [compactStressComponent, hNe, ↓reduceIte, profile,
      ContinuousLinearEquiv.apply_symm_apply, hTime, one_mul]
  · rw [spaceBump_zero_off y hy]
    simp only [linearizedStressComponent, compactStress_off _ _ hy, map_zero, Finsupp.zero_apply]

private noncomputable def positiveKernel (y : Space 3) : ℝ := spaceBump y / ‖y - observer‖

private lemma positiveKernel_zero_off (y : Space 3) (hy : y ∉ sourceBall) :
    positiveKernel y = 0 := by
  simp [positiveKernel, spaceBump_zero_off y hy]

private lemma positiveKernel_integral : 0 < ∫ y in sourceBall, positiveKernel y := by
  have hBall : IsCompact sourceBall := isCompact_closedBall _ _
  have hDistance : Continuous (fun y : Space 3 => ‖y - observer‖) :=
    (continuous_id.sub continuous_const).norm
  have hContinuous : Continuous positiveKernel := by
    apply continuous_iff_continuousAt.2
    intro y
    by_cases hy : y = observer
    · subst y
      apply continuousAt_const.congr (f := fun _ : Space 3 => (0 : ℝ))
      filter_upwards [hBall.isClosed.isOpen_compl.mem_nhds exterior] with z hz
      exact (positiveKernel_zero_off z hz).symm
    · exact spaceBump.continuous.continuousAt.div hDistance.continuousAt
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  have hInt : Integrable positiveKernel :=
    hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hBall positiveKernel_zero_off)
  have hNonneg (y : Space 3) : 0 ≤ positiveKernel y :=
    div_nonneg spaceBump.nonneg (norm_nonneg _)
  have hAtZero : positiveKernel 0 = 1 / 2 := by
    have hCenter : spaceBump 0 = 1 := spaceBump.one_of_mem_closedBall (by simp [spaceBump])
    simp [positiveKernel, observer_norm, hCenter]
  have hPositive : 0 < ∫ y, positiveKernel y :=
    integral_pos_of_integrable_nonneg_ne_zero hContinuous hInt hNonneg (by rw [hAtZero]; norm_num)
  have hRestrict : (∫ y in sourceBall, positiveKernel y) = ∫ y, positiveKernel y := by
    rw [← integral_indicator hBall.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ sourceBall
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, positiveKernel_zero_off y hy]
  exact hRestrict.symm ▸ hPositive

set_option maxHeartbeats 700000 in
/-- The compact manufactured stress obeys raised conservation. Its sampled
spatial component is the nonnegative spatial bump, so the exterior native
trace reversal has the strict negative sign at unit coupling. -/
example : ∃ P : MetricPerturbation 3, (∀ p j, IsLorenzGauge P p j) ∧
    P.traceReversed.hComp ((coordinates 3).symm (2, observer)) a a < 0 := by
  obtain ⟨P, _, _, _, hGauge, _, _, hKernel, _⟩ :=
    retarded_linearizedEinstein_spatial_kernel_exterior 1 compactStress
      compact_component_smooth compact_component_symm compactStress_compact compactStress_conserved
      sourceBall (isCompact_closedBall _ _) compactStress_off
  refine ⟨P, hGauge, ?_⟩
  rw [(hKernel 2 observer exterior a a).2]
  simp only [compact_sample, mul_one]
  exact mul_neg_of_neg_of_pos (by norm_num) positiveKernel_integral
