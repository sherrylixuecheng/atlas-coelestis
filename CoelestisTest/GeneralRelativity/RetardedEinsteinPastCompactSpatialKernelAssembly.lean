import Coelestis.GeneralRelativity.RetardedEinsteinPastCompactSpatialKernelAssembly
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # GR-09 · Exterior propagation of a genuinely noncompact switched source -/

set_option autoImplicit false

open Coelestis.GeneralRelativity KleinGordon.Spacetime GreenOperator MeasureTheory Minkowski SpaceTime
open Set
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
  Real.smoothTransition (coordinates 3 p).1 * spaceBump (coordinates 3 p).2

private lemma switched_smooth : ContDiff ℝ ∞ switchedField :=
  ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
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
  have hp : switchedField p = 1 := by
    simp [switchedField, p, ContinuousLinearEquiv.apply_symm_apply, bump_center,
      Real.smoothTransition.one_of_one_le hs]
  have hpS : p ∈ tsupport switchedField := subset_tsupport _ (by simp [Function.mem_support, hp])
  have hUpper : s ≤ b := by
    have hBound := hb ⟨p, hpS, rfl⟩
    simpa [p, ContinuousLinearEquiv.apply_symm_apply] using hBound
  dsimp [s] at hUpper
  linarith [le_max_left b (1 : ℝ)]

private noncomputable def switchedSource : (wave).pastCompactFields rel :=
  ⟨⟨switchedField, switched_smooth⟩, switched_past⟩

private lemma switched_coordinates (s : ℝ) (y : Space 3) :
    retardedPastCompactCoordinateSource switchedSource s y =
      Real.smoothTransition s * spaceBump y := by
  change switchedField ((coordinates 3).symm (s, y)) = _
  simp [switchedField, ContinuousLinearEquiv.apply_symm_apply]

private lemma switched_off (s : ℝ) (y : Space 3) (hy : y ∉ sourceBall) :
    retardedPastCompactCoordinateSource switchedSource s y = 0 := by
  rw [switched_coordinates, image_eq_zero_of_notMem_tsupport hy, mul_zero]

private noncomputable def response (s : ℝ) : ℝ :=
  ((loc).retardedSection green switchedSource : X → ℝ) ((coordinates 3).symm (s, observer))

/-- The source persists for arbitrarily large time. The early observer
has no retarded signal; at the later event the retarded cone reaches the
nonzero source and the actual Green extension is strictly positive. -/
example : ¬ HasCompactSupport switchedField ∧ response (-1) = 0 ∧ 0 < response 4 := by
  have hK : IsCompact sourceBall := spaceBump.hasCompactSupport
  refine ⟨switched_not_compact, ?_, ?_⟩
  · unfold response
    rw [(retarded_wave_pastCompact_spatial_kernel_exterior switchedSource sourceBall hK
      switched_off (-1) observer observer_exterior).2]
    have hBefore (y : Space 3) :
        retardedPastCompactCoordinateSource switchedSource (-1 - ‖y - observer‖) y = 0 := by
      rw [switched_coordinates, Real.smoothTransition.zero_of_nonpos, zero_mul]
      linarith [norm_nonneg (y - observer)]
    simp [hBefore]
  · let g (y : Space 3) :=
      retardedPastCompactCoordinateSource switchedSource (4 - ‖y - observer‖) y / ‖y - observer‖
    obtain ⟨hg, hGreen⟩ :=
      retarded_wave_pastCompact_spatial_kernel_exterior switchedSource sourceBall hK
        switched_off 4 observer observer_exterior
    have hZero (y : Space 3) (hy : y ∉ sourceBall) : g y = 0 := by
      simp [g, switched_off _ y hy]
    have hDistance : Continuous (fun y : Space 3 => ‖y - observer‖) :=
      (continuous_id.sub continuous_const).norm
    have hNumerator : Continuous (fun y =>
        retardedPastCompactCoordinateSource switchedSource (4 - ‖y - observer‖) y) := by
      simp_rw [switched_coordinates]
      exact (Real.smoothTransition.continuous.comp (continuous_const.sub hDistance)).mul spaceBump.continuous
    have hContinuous : Continuous g := by
      apply continuous_iff_continuousAt.2
      intro y
      by_cases hy : y = observer
      · subst y
        apply continuousAt_const.congr (f := fun _ : Space 3 => (0 : ℝ))
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds observer_exterior] with z hz
        exact (hZero z hz).symm
      · exact hNumerator.continuousAt.div hDistance.continuousAt
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
    have hNonneg (y : Space 3) : 0 ≤ g y := by
      change 0 ≤ retardedPastCompactCoordinateSource switchedSource
        (4 - ‖y - observer‖) y / ‖y - observer‖
      rw [switched_coordinates]
      exact div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) spaceBump.nonneg) (norm_nonneg _)
    have hAtZero : g 0 = 1 / 2 := by
      simp [g, switched_coordinates, observer_norm, bump_center, Real.smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ 4 - 2 by norm_num)]
    have hPositive : 0 < ∫ y, g y :=
      integral_pos_of_integrable_nonneg_ne_zero hContinuous hg hNonneg (by rw [hAtZero]; norm_num)
    have hRestrict : (∫ y in sourceBall, g y) = ∫ y, g y := by
      rw [← integral_indicator hK.isClosed.measurableSet]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        by_cases hy : y ∈ sourceBall
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, hZero y hy]
    unfold response
    rw [hGreen]
    change 0 < (1 / (4 * Real.pi)) * ∫ y in sourceBall, g y
    rw [hRestrict]
    exact mul_pos (by positivity) hPositive
