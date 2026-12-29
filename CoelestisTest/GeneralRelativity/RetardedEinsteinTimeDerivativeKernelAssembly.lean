import Coelestis.GeneralRelativity.RetardedEinsteinTimeDerivativeKernelAssembly
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # GR-09 · Positive retarded slope of a noncompact activated affine source -/

set_option autoImplicit false

open Coelestis.GeneralRelativity KleinGordon.Spacetime GreenOperator MeasureTheory Minkowski SpaceTime
open Set Filter
open scoped ContDiff Topology

private abbrev X := SpaceTime 3
local notation "wave" => equation (d := 3) (V := ℝ) 0
local notation "rel" => causalRelation 3
local notation "loc" => Minkowski.smoothPastLocalization wave
local notation "green" => realRetardedGreenOperator (d := 3) 0

private noncomputable def spaceBump : ContDiffBump (0 : Space 3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def sourceBall : Set (Space 3) := tsupport (spaceBump : Space 3 → ℝ)

private noncomputable def observer : Space 3 := (2 : ℝ) • (Space.basis 0 : Space 3)

private lemma observer_norm : ‖observer‖ = 2 := by
  rw [observer, norm_smul, Space.basis.norm_eq_one]
  norm_num

private lemma observer_exterior : observer ∉ sourceBall := by
  change observer ∉ tsupport (spaceBump : Space 3 → ℝ)
  rw [spaceBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, observer_norm]
  norm_num [spaceBump]

private lemma bump_center : spaceBump 0 = 1 :=
  spaceBump.one_of_mem_closedBall (by simp [spaceBump])

private noncomputable def switchedField (p : X) : ℝ :=
  ((coordinates 3 p).1 * Real.smoothTransition (coordinates 3 p).1) * spaceBump (coordinates 3 p).2

private lemma switched_smooth : ContDiff ℝ ∞ switchedField :=
  (((contDiff_id.mul Real.smoothTransition.contDiff).comp contDiff_fst).mul
    (spaceBump.contDiff.comp contDiff_snd)).comp (coordinates 3).contDiff

private lemma switched_support :
    tsupport switchedField ⊆ (coordinates 3) ⁻¹' (Ici (0 : ℝ) ×ˢ sourceBall) := by
  apply closure_minimal _ ((isClosed_Ici.prod (isClosed_tsupport _)).preimage (coordinates 3).continuous)
  intro p hp
  refine ⟨?_, ?_⟩
  · change 0 ≤ ((coordinates 3) p).1
    by_contra! ht
    exact hp (by simp [switchedField, Real.smoothTransition.zero_of_nonpos ht.le])
  · by_contra h
    exact hp (by simp [switchedField, image_eq_zero_of_notMem_tsupport h])

private lemma switched_past : (rel).IsPastCompact (tsupport switchedField) := by
  intro A hA
  have hTime : Continuous (fun p : X => (coordinates 3 p).1) :=
    continuous_fst.comp (coordinates 3).continuous
  obtain ⟨b, hb⟩ := (hA.image hTime).bddAbove
  let B := (coordinates 3).symm '' (Icc 0 b ×ˢ sourceBall)
  have hB : IsCompact B :=
    (isCompact_Icc.prod spaceBump.hasCompactSupport).image (coordinates 3).symm.continuous
  apply hB.of_isClosed_subset ((isClosed_tsupport _).inter (Minkowski.isClosed_causalPast hA))
  rintro p ⟨hp, q, hq, hpq⟩
  have hpS := switched_support hp
  have hpT := (precedes_iff_coordinates p q).mp hpq
  have hqT : (coordinates 3 q).1 ≤ b := hb ⟨q, hq, rfl⟩
  have hpUpper : (coordinates 3 p).1 ≤ b := by
    linarith [norm_nonneg ((coordinates 3 q).2 - (coordinates 3 p).2)]
  exact ⟨coordinates 3 p, ⟨⟨hpS.1, hpUpper⟩, hpS.2⟩, (coordinates 3).symm_apply_apply p⟩

private lemma switched_not_compact : ¬ HasCompactSupport switchedField := by
  intro h
  have hTime : Continuous (fun p : X => (coordinates 3 p).1) :=
    continuous_fst.comp (coordinates 3).continuous
  obtain ⟨b, hb⟩ := (h.image hTime).bddAbove
  let s : ℝ := max b 1 + 1
  let p : X := (coordinates 3).symm (s, 0)
  have hs : 1 ≤ s := by dsimp [s]; linarith [le_max_right b (1 : ℝ)]
  have hp : switchedField p = s := by
    simp [switchedField, p, ContinuousLinearEquiv.apply_symm_apply, bump_center,
      Real.smoothTransition.one_of_one_le hs]
  have hs0 : s ≠ 0 := by linarith
  have hpS : p ∈ tsupport switchedField := subset_tsupport _ (by simp [Function.mem_support, hp, hs0])
  have hUpper : s ≤ b := by
    have hBound := hb ⟨p, hpS, rfl⟩
    simpa [p, ContinuousLinearEquiv.apply_symm_apply] using hBound
  dsimp [s] at hUpper
  linarith [le_max_left b (1 : ℝ)]

private noncomputable def switchedSource : (wave).pastCompactFields rel :=
  ⟨⟨switchedField, switched_smooth⟩, switched_past⟩

private lemma switched_coordinates (s : ℝ) (y : Space 3) :
    retardedPastCompactCoordinateSource switchedSource s y =
      (s * Real.smoothTransition s) * spaceBump y := by
  change switchedField ((coordinates 3).symm (s, y)) = _
  simp [switchedField, ContinuousLinearEquiv.apply_symm_apply]

private lemma switched_off (s : ℝ) (y : Space 3) (hy : y ∉ sourceBall) :
    retardedPastCompactCoordinateSource switchedSource s y = 0 := by
  rw [switched_coordinates, image_eq_zero_of_notMem_tsupport hy, mul_zero]

private noncomputable def response (s : ℝ) : ℝ :=
  ((loc).retardedSection green switchedSource : X → ℝ) ((coordinates 3).symm (s, observer))

private lemma switched_time_derivative (s : ℝ) (y : Space 3) (hs : 1 < s) :
    ∂_ (Sum.inl 0) switchedField ((coordinates 3).symm (s, y)) = spaceBump y := by
  let e := (coordinates 3).symm
  let p := e (s, y)
  let path := fun u : ℝ => e (u, y)
  have hLine : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hPath : HasDerivAt path (Lorentz.Vector.basis (Sum.inl 0)) s := by
    have he : e (1, 0) = Lorentz.Vector.basis (Sum.inl 0) := by
      change (coordinates 3).symm (1, 0) = _
      rw [← coordinates_basis_time, ContinuousLinearEquiv.symm_apply_apply]
    rw [← he]
    exact e.hasFDerivAt.comp_hasDerivAt s hLine
  have hNative := (switched_smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt s hPath
  have hAffine : (switchedField ∘ path) =ᶠ[𝓝 s] (fun u => u * spaceBump y) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    change 1 < u at hu
    simp [switchedField, path, e, ContinuousLinearEquiv.apply_symm_apply,
      Real.smoothTransition.one_of_one_le hu.le]
  have hOrd := hNative.deriv
  rw [hAffine.deriv_eq] at hOrd
  have hD : HasDerivAt (fun u : ℝ => u * spaceBump y) (spaceBump y) s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const (spaceBump y)
  exact hOrd.symm.trans hD.deriv

private noncomputable def slopeKernel (y : Space 3) : ℝ := spaceBump y / ‖y - observer‖

private lemma slopeKernel_zero_off (y : Space 3) (hy : y ∉ sourceBall) : slopeKernel y = 0 := by
  simp [slopeKernel, image_eq_zero_of_notMem_tsupport hy]

private lemma slopeKernel_positive : 0 < ∫ y in sourceBall, slopeKernel y := by
  have hK : IsCompact sourceBall := spaceBump.hasCompactSupport
  have hDistance : Continuous (fun y : Space 3 => ‖y - observer‖) :=
    (continuous_id.sub continuous_const).norm
  have hContinuous : Continuous slopeKernel := by
    apply continuous_iff_continuousAt.2
    intro y
    by_cases hy : y = observer
    · subst y
      apply continuousAt_const.congr (f := fun _ : Space 3 => (0 : ℝ))
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds observer_exterior] with z hz
      exact (slopeKernel_zero_off z hz).symm
    · exact spaceBump.continuous.continuousAt.div hDistance.continuousAt
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  have hInt : Integrable slopeKernel :=
    hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hK slopeKernel_zero_off)
  have hNonneg (y : Space 3) : 0 ≤ slopeKernel y :=
    div_nonneg spaceBump.nonneg (norm_nonneg _)
  have hAtZero : slopeKernel 0 = 1 / 2 := by
    simp [slopeKernel, observer_norm, bump_center]
  have hPositive : 0 < ∫ y, slopeKernel y :=
    integral_pos_of_integrable_nonneg_ne_zero hContinuous hInt hNonneg (by rw [hAtZero]; norm_num)
  have hRestrict : (∫ y in sourceBall, slopeKernel y) = ∫ y, slopeKernel y := by
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ sourceBall
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, slopeKernel_zero_off y hy]
  rwa [hRestrict]

/-- The switched source has no compact time support. At time 5 its
retarded response has the strictly positive slope given by the known
post-activation spatial bump kernel. -/
example : ¬ HasCompactSupport switchedField ∧
    HasDerivAt response ((1 / (4 * Real.pi)) * ∫ y in sourceBall, slopeKernel y) 5 ∧
    0 < deriv response 5 := by
  have hK : IsCompact sourceBall := spaceBump.hasCompactSupport
  have hD := retarded_wave_pastCompact_spatial_kernel_hasDerivAt switchedSource sourceBall hK
    switched_off 5 observer observer_exterior
  have hInt : (∫ y in sourceBall, ∂_ (Sum.inl 0) switchedField
        ((coordinates 3).symm (5 - ‖y - observer‖, y)) / ‖y - observer‖) =
        ∫ y in sourceBall, slopeKernel y := by
    apply setIntegral_congr_fun hK.isClosed.measurableSet
    intro y hy
    have hyNorm : ‖y‖ ≤ 1 := by
      change y ∈ tsupport (spaceBump : Space 3 → ℝ) at hy
      rw [spaceBump.tsupport_eq] at hy
      simpa [spaceBump, Metric.mem_closedBall, dist_zero_right] using hy
    have hDist := norm_sub_le y observer
    rw [observer_norm] at hDist
    have hTime : 1 < 5 - ‖y - observer‖ := by linarith
    exact congrArg (fun numerator : ℝ => numerator / ‖y - observer‖)
      (switched_time_derivative (5 - ‖y - observer‖) y hTime)
  change HasDerivAt response ((1 / (4 * Real.pi)) * ∫ y in sourceBall,
    ∂_ (Sum.inl 0) switchedField ((coordinates 3).symm (5 - ‖y - observer‖, y)) /
      ‖y - observer‖) 5 at hD
  rw [hInt] at hD
  refine ⟨switched_not_compact, hD, ?_⟩
  rw [hD.deriv]
  exact mul_pos (by positivity) slopeKernel_positive
