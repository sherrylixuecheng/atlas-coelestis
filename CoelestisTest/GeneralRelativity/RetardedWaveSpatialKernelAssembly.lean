import Coelestis.GeneralRelativity.RetardedWaveSpatialKernelAssembly
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # GR-09 · A nonzero compact source observed before emission -/

set_option autoImplicit false

open Coelestis.GeneralRelativity KleinGordon.Spacetime MeasureTheory Minkowski SpaceTime
open scoped ContDiff

private noncomputable def timeBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def spaceBump : ContDiffBump (0 : Space 3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def sourceProfile (p : ℝ × Space 3) : ℝ :=
  timeBump p.1 * spaceBump p.2

private noncomputable def compactSource : TestField 3 ℝ := by
  have hSmooth : ContDiff ℝ ∞ sourceProfile :=
    (timeBump.contDiff.comp contDiff_fst).mul (spaceBump.contDiff.comp contDiff_snd)
  have hCompact : HasCompactSupport sourceProfile := by
    apply HasCompactSupport.intro (timeBump.hasCompactSupport.prod spaceBump.hasCompactSupport)
    intro p hp
    by_cases ht : p.1 ∈ tsupport (timeBump : ℝ → ℝ)
    · have hx : p.2 ∉ tsupport (spaceBump : Space 3 → ℝ) := fun h => hp ⟨ht, h⟩
      simp [sourceProfile, image_eq_zero_of_notMem_tsupport hx]
    · simp [sourceProfile, image_eq_zero_of_notMem_tsupport ht]
  exact ⟨⟨sourceProfile ∘ coordinates 3, hSmooth.comp (coordinates 3).contDiff⟩,
    hCompact.comp_homeomorph (coordinates 3).toHomeomorph⟩

private lemma compact_source_coordinates (t : ℝ) (y : Space 3) :
    retardedWaveCoordinateSource compactSource t y = timeBump t * spaceBump y := by
  change sourceProfile ((coordinates 3) ((coordinates 3).symm (t, y))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private noncomputable def observer : Space 3 := (2 : ℝ) • (Space.basis 0 : Space 3)

private noncomputable def sourceSupport : Set (Space 3) := tsupport (spaceBump : Space 3 → ℝ)

private lemma source_zero_off (s : ℝ) (y : Space 3) (hy : y ∉ sourceSupport) :
    retardedWaveCoordinateSource compactSource s y = 0 := by
  simp [compact_source_coordinates, image_eq_zero_of_notMem_tsupport hy]

private lemma observer_norm : ‖observer‖ = 2 := by
  rw [observer, norm_smul, Space.basis.norm_eq_one]
  norm_num

private lemma observer_exterior : observer ∉ sourceSupport := by
  change observer ∉ tsupport (spaceBump : Space 3 → ℝ)
  rw [spaceBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, observer_norm]
  norm_num [spaceBump]

private lemma time_bump_center : timeBump 0 = 1 :=
  timeBump.one_of_mem_closedBall (by simp [timeBump])

private lemma space_bump_center : spaceBump 0 = 1 :=
  spaceBump.one_of_mem_closedBall (by simp [spaceBump])

/-- The compact source is nonzero at the center of its spacetime support.
The exterior response at time −2 vanishes because all sampled emission
times lie before the source turns on. -/
example : retardedWaveCoordinateSource compactSource 0 0 = 1 ∧
    ((realRetardedGreenOperator (d := 3) 0).toLinearMap compactSource : SpaceTime 3 → ℝ)
      ((coordinates 3).symm (-2, observer)) = 0 := by
  refine ⟨by rw [compact_source_coordinates, time_bump_center, space_bump_center, one_mul], ?_⟩
  rw [(retarded_wave_spatial_kernel_exterior compactSource sourceSupport spaceBump.hasCompactSupport
    source_zero_off (-2) observer observer_exterior).2]
  have hBefore (y : Space 3) :
      retardedWaveCoordinateSource compactSource (-2 - ‖y - observer‖) y = 0 := by
    have hNotMem : (-2 - ‖y - observer‖) ∉ tsupport (timeBump : ℝ → ℝ) := by
      rw [timeBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      intro h
      have hLower := (abs_le.mp h).1
      change -(1 : ℝ) ≤ -2 - ‖y - observer‖ at hLower
      linarith [norm_nonneg (y - observer)]
    simp [compact_source_coordinates, image_eq_zero_of_notMem_tsupport hNotMem]
  simp [hBefore]

/-- At time two the exact cone from the exterior observer meets the center
of the compact source. Positivity of the kernel gives a strictly positive
actual retarded response. -/
example : 0 <
    ((realRetardedGreenOperator (d := 3) 0).toLinearMap compactSource : SpaceTime 3 → ℝ)
      ((coordinates 3).symm (2, observer)) := by
  have hK : IsCompact sourceSupport := spaceBump.hasCompactSupport
  let g (y : Space 3) := retardedWaveCoordinateSource compactSource (2 - ‖y - observer‖) y /
    ‖y - observer‖
  obtain ⟨hg, hGreen⟩ :=
    retarded_wave_spatial_kernel_exterior compactSource sourceSupport hK source_zero_off 2 observer observer_exterior
  have hZero (y : Space 3) (hy : y ∉ sourceSupport) : g y = 0 := by simp [g, source_zero_off _ y hy]
  have hDistance : Continuous (fun y : Space 3 => ‖y - observer‖) :=
    (continuous_id.sub continuous_const).norm
  have hNumerator : Continuous (fun y =>
      retardedWaveCoordinateSource compactSource (2 - ‖y - observer‖) y) := by
    simp_rw [compact_source_coordinates]
    exact (timeBump.continuous.comp (continuous_const.sub hDistance)).mul spaceBump.continuous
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
    change 0 ≤ retardedWaveCoordinateSource compactSource (2 - ‖y - observer‖) y / ‖y - observer‖
    rw [compact_source_coordinates]
    exact div_nonneg (mul_nonneg (timeBump.nonneg) (spaceBump.nonneg)) (norm_nonneg _)
  have hAtZero : g 0 = 1 / 2 := by
    simp [g, observer_norm, compact_source_coordinates, time_bump_center, space_bump_center]
  have hPositive : 0 < ∫ y, g y :=
    integral_pos_of_integrable_nonneg_ne_zero hContinuous hg hNonneg (by rw [hAtZero]; norm_num)
  have hRestrict : (∫ y in sourceSupport, g y) = ∫ y, g y := by
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ sourceSupport
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hZero y hy]
  rw [hGreen]
  change 0 < (1 / (4 * Real.pi)) * ∫ y in sourceSupport, g y
  rw [hRestrict]
  exact mul_pos (by positivity) hPositive
