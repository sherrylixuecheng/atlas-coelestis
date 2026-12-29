import Coelestis.GeneralRelativity.OppenheimerSnyder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# GR-26 · Central outgoing null characteristics during Oppenheimer–Snyder collapse

For a dust ball with `0 < r_c < 2`, its unit-sphere polar boundary angle is
`χ_b = 2 arctan(r_c/2)`. In conformal development angle η, an admissible ray emitted
at the center has `η_e ≥ 0` and first reaches the boundary at `η_e + χ_b < π`.
The constructed ray has an actual future null tangent in the regular interior FLRW
chart. Its parameter is η.

The surface crosses `R = 2M` at phase `π - 2χ_b`. For admissible collapsing-branch
emissions, arrival is before, at, or after this crossing according to the order of
`η_e` and `π - 3χ_b`. The threshold need not lie in the admissible emission interval.

Catalogue id: GR-26. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set Lightlike Lightlike.Cosmology

namespace Coelestis.GeneralRelativity

/-- Proper FLRW time as a function of the dust development angle. -/
noncomputable def osPhaseProperTime (am η : ℝ) : ℝ := am / 2 * (η + sin η)

/-- Polar location of the comoving boundary in the unit three-sphere. -/
noncomputable def osBoundaryPolarAngle (rc : ℝ) : ℝ := 2 * arctan (rc / 2)

/-- A central outgoing characteristic written directly in the Cartesian interior chart. -/
noncomputable def osOutgoingCenterRay (am ηe η : ℝ) : Fin 4 → ℝ :=
  ![osPhaseProperTime am η, 2 * tan ((η - ηe) / 2), 0, 0]

private theorem os_boundary_polar_angle_bounds {rc : ℝ} (hrc : 0 < rc) (hrc₂ : rc < 2) :
    osBoundaryPolarAngle rc ∈ Ioo 0 (π / 2) := by
  have hp : 0 < arctan (rc / 2) := arctan_pos.mpr (by positivity)
  have hq : arctan (rc / 2) < π / 4 := by
    rw [← arctan_one, arctan_lt_arctan_iff]
    linarith
  unfold osBoundaryPolarAngle
  exact ⟨by linarith, by linarith⟩

private theorem os_boundary_sin_polar_angle (rc : ℝ) :
    sin (osBoundaryPolarAngle rc) = osSinChi rc := by
  let z := rc / 2
  let s := √(1 + z ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hSq : s ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  unfold osBoundaryPolarAngle
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  change 2 * (z / s) * (1 / s) = osSinChi rc
  calc
    _ = (2 * z) / s ^ 2 := by field_simp [hs.ne'] <;> ring
    _ = _ := by
      rw [hSq]
      unfold osSinChi
      dsimp [z]
      congr 1 <;> ring

private theorem os_phase_proper_time_derivative {am : ℝ} (ham : am ≠ 0) (η : ℝ) :
    HasDerivAt (osPhaseProperTime am) (osScale am (osPhaseProperTime am η)) η := by
  have h := ((hasDerivAt_id' η).add (Real.hasDerivAt_sin η)).const_mul (am / 2)
  change HasDerivAt (fun s : ℝ => am / 2 * (s + sin s))
    (osScale am (am / 2 * (η + sin η))) η
  rw [(os_cycloid ham η).2]
  simpa only [Pi.add_apply, id_eq] using h

private theorem os_phase_proper_time_strictMonoOn {am : ℝ} (ham : 0 < am) :
    StrictMonoOn (osPhaseProperTime am) (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (show Continuous (osPhaseProperTime am) from by unfold osPhaseProperTime; fun_prop).continuousOn
  · intro η hη
    rw [interior_Icc] at hη
    rw [(os_phase_proper_time_derivative ham.ne' η).deriv]
    change 0 < osScale am (am / 2 * (η + sin η))
    rw [(os_cycloid ham.ne' η).2]
    have hc := Real.strictAntiOn_cos ⟨hη.1.le, hη.2.le⟩
      (show π ∈ Icc 0 π from ⟨pi_pos.le, le_rfl⟩) hη.2
    rw [cos_pi] at hc
    exact mul_pos (by positivity) (by linarith)

private theorem os_phase_proper_time_in_interval {am η : ℝ} (ham : 0 < am)
    (hη : η ∈ Ico 0 π) : osPhaseProperTime am η ∈ osInterval am := by
  have hMono := os_phase_proper_time_strictMonoOn ham
  have hzero : osPhaseProperTime am 0 = 0 := by simp [osPhaseProperTime]
  have hEnd : osPhaseProperTime am π = osCollapseTime am := by
    simp [osPhaseProperTime, osCollapseTime] <;> ring
  have h0 : 0 ≤ osPhaseProperTime am η := by
    rw [← hzero]
    exact hMono.monotoneOn ⟨le_rfl, pi_pos.le⟩ ⟨hη.1, hη.2.le⟩ hη.1
  have hlt : osPhaseProperTime am η < osCollapseTime am := by
    rw [← hEnd]
    exact hMono ⟨hη.1, hη.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hη.2
  have hT : 0 < osCollapseTime am := by unfold osCollapseTime; positivity
  change -osCollapseTime am < osPhaseProperTime am η ∧ _
  exact ⟨(neg_lt_zero.mpr hT).trans_le h0, hlt⟩

/-- The exact development phase of the dust surface at its collapsing radius crossing. -/
theorem os_explicit_surface_crossing_phase {am rc : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2) :
    let ηH := π - 2 * osBoundaryPolarAngle rc
    let τH := osPhaseProperTime am ηH
    τH ∈ Ioo 0 (osCollapseTime am) ∧ osRadius am rc τH = 2 * osMass am rc := by
  intro ηH τH
  let χ := osBoundaryPolarAngle rc
  have hχ : χ ∈ Ioo 0 (π / 2) := os_boundary_polar_angle_bounds hrc hrc₂
  have hηH : ηH ∈ Ioo 0 π := by
    change 0 < π - 2 * χ ∧ π - 2 * χ < π
    constructor <;> linarith [hχ.1, hχ.2]
  have hClock := os_phase_proper_time_strictMonoOn ham
  have h0 := hClock (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show ηH ∈ Icc 0 π from ⟨hηH.1.le, hηH.2.le⟩) hηH.1
  have hπ := hClock (show ηH ∈ Icc 0 π from ⟨hηH.1.le, hηH.2.le⟩)
    (show π ∈ Icc 0 π from ⟨pi_pos.le, le_rfl⟩) hηH.2
  have hT0 : 0 < τH := by simpa [osPhaseProperTime, τH] using h0
  have hTc : τH < osCollapseTime am := by
    have hEnd : osPhaseProperTime am π = osCollapseTime am := by
      simp [osPhaseProperTime, osCollapseTime] <;> ring
    rw [← hEnd]
    exact hπ
  refine ⟨⟨hT0, hTc⟩, ?_⟩
  have ha : osScale am τH = am / 2 * (1 + cos ηH) := (os_cycloid ham.ne' ηH).2
  have hsin : sin χ = osSinChi rc := os_boundary_sin_polar_angle rc
  have hcos : cos ηH = 2 * osSinChi rc ^ 2 - 1 := by
    change cos (π - 2 * χ) = _
    rw [cos_pi_sub, cos_two_mul_eq_one_sub, hsin]
    ring
  rw [osRadius, ha, hcos]
  unfold osMass
  ring

/-- A future radial null ray from the center reaches the comoving boundary for the first time
at development angle `η_e + χ_b`. Its actual chart velocity is given explicitly. -/
theorem os_outgoing_center_null_characteristic {am rc ηe : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2)
    (hEmission : 0 ≤ ηe) (hRegular : ηe + osBoundaryPolarAngle rc < π) :
    let ηb := ηe + osBoundaryPolarAngle rc
    let q := osOutgoingCenterRay am ηe
    let v (η : ℝ) : Fin 4 → ℝ := ![osScale am (q η 0), 1 + (q η 1) ^ 2 / 4, 0, 0]
    q ηe = ![osPhaseProperTime am ηe, 0, 0, 0] ∧
    q ηb = ![osPhaseProperTime am ηb, rc, 0, 0] ∧
    (∀ η ∈ Icc ηe ηb,
      q η ∈ flrwDomain (osInterval am) 1 ∧ HasDerivAt q (v η) η ∧
        metricPair (flrwMetric (osScale am) 1) (q η) (v η) (v η) = 0 ∧ 0 < v η 0) ∧
    (∀ η ∈ Ico ηe ηb, 0 ≤ q η 1 ∧ q η 1 < rc) := by
  intro ηb q v
  let χ := osBoundaryPolarAngle rc
  have hχ : χ ∈ Ioo 0 (π / 2) := os_boundary_polar_angle_bounds hrc hrc₂
  have hHalf (η : ℝ) (hη : η ∈ Icc ηe ηb) : (η - ηe) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    have hLower : ηe ≤ η := hη.1
    have hUpper : η ≤ ηe + χ := hη.2
    exact ⟨by linarith [pi_pos], by linarith [hχ.2]⟩
  have hEndAngle : (ηb - ηe) / 2 = arctan (rc / 2) := by
    change (ηe + 2 * arctan (rc / 2) - ηe) / 2 = _
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [q, osOutgoingCenterRay]
  · change ![osPhaseProperTime am ηb, 2 * tan ((ηb - ηe) / 2), 0, 0] =
      ![osPhaseProperTime am ηb, rc, 0, 0]
    have hRadius : 2 * tan ((ηb - ηe) / 2) = rc := by rw [hEndAngle, tan_arctan]; ring
    rw [hRadius]
  · intro η hη
    have hTimeRange : η ∈ Ico 0 π := ⟨hEmission.trans hη.1, hη.2.trans_lt hRegular⟩
    have hValidTime : q η 0 ∈ osInterval am := os_phase_proper_time_in_interval ham hTimeRange
    have hPosition : spatialNormSq (q η) = (q η 1) ^ 2 := by
      simp [spatialNormSq, q, osOutgoingCenterRay, Fin.sum_univ_three]
    have hScale : 0 < osScale am (q η 0) := osScale_pos ham hValidTime
    let arg := (η - ηe) / 2
    have hCos : 0 < cos arg := Real.cos_pos_of_mem_Ioo (hHalf η hη)
    have hAngle : HasDerivAt (fun t : ℝ => (t - ηe) / 2) (1 / 2) η :=
      ((hasDerivAt_id' η).sub_const ηe).div_const 2
    have hRadial : HasDerivAt (fun t => q t 1) (1 + (q η 1) ^ 2 / 4) η := by
      change HasDerivAt (fun t => 2 * tan ((t - ηe) / 2)) (1 + (2 * tan arg) ^ 2 / 4) η
      have hTan : HasDerivAt tan (1 / cos arg ^ 2) arg := Real.hasDerivAt_tan hCos.ne'
      have h := (hTan.comp η hAngle).const_mul 2
      refine h.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hCos.ne']
      nlinarith [sin_sq_add_cos_sq arg]
    have hVelocity : HasDerivAt q (v η) η := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact os_phase_proper_time_derivative ham.ne' η
      · exact hRadial
      · exact hasDerivAt_const η 0
      · exact hasDerivAt_const η 0
    have hDen : 0 < 1 + (q η 1) ^ 2 / 4 := by positivity
    refine ⟨⟨hValidTime, by rw [hPosition]; positivity⟩, hVelocity, ?_, hScale⟩
    have hMetric : flrwMetric (osScale am) 1 (q η) =
        Matrix.diagonal (fun i => if i = 0 then -1 else
          (osScale am (q η 0) / (1 + (q η 1) ^ 2 / 4)) ^ 2) := by
      simp [flrwMetric, hPosition]
    unfold metricPair
    rw [hMetric]
    simp [Fin.sum_univ_four, Matrix.diagonal_apply, v] <;>
      field_simp [hDen.ne'] <;> ring
  · intro η hη
    have hηClosed : η ∈ Icc ηe ηb := ⟨hη.1, hη.2.le⟩
    have hEndClosed : ηb ∈ Icc ηe ηb := ⟨by change ηe ≤ ηe + χ; linarith [hχ.1], le_rfl⟩
    have hZero : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [pi_pos], by positivity⟩
    have hLower : tan 0 ≤ tan ((η - ηe) / 2) :=
      Real.strictMonoOn_tan.monotoneOn hZero (hHalf η hηClosed) (by linarith [hη.1])
    have hUpper : tan ((η - ηe) / 2) < tan ((ηb - ηe) / 2) :=
      Real.strictMonoOn_tan (hHalf η hηClosed) (hHalf ηb hEndClosed) (by linarith [hη.2])
    rw [tan_zero] at hLower
    rw [hEndAngle, tan_arctan] at hUpper
    change 0 ≤ 2 * tan ((η - ηe) / 2) ∧ 2 * tan ((η - ηe) / 2) < rc
    exact ⟨by linarith, by linarith⟩

/-- For each admissible emission, the surface radius at first arrival is above, equal to,
or below (2M) exactly as the emission phase is below, equal to, or above the threshold.
Only regular interior rays emitted on the collapsing branch are compared. -/
theorem os_center_ray_arrival_crossing_order {am rc ηe : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2)
    (hEmission : 0 ≤ ηe) (hRegular : ηe + osBoundaryPolarAngle rc < π) :
    let ηb := ηe + osBoundaryPolarAngle rc
    let radiusAtArrival := osRadius am rc (osOutgoingCenterRay am ηe ηb 0)
    let threshold := π - 3 * osBoundaryPolarAngle rc
    (2 * osMass am rc < radiusAtArrival ↔ ηe < threshold) ∧
    (radiusAtArrival = 2 * osMass am rc ↔ ηe = threshold) ∧
    (radiusAtArrival < 2 * osMass am rc ↔ threshold < ηe) := by
  intro ηb radiusAtArrival threshold
  let χ := osBoundaryPolarAngle rc
  let ηH := π - 2 * χ
  let R (η : ℝ) := osRadius am rc (osPhaseProperTime am η)
  have hχ : χ ∈ Ioo 0 (π / 2) := os_boundary_polar_angle_bounds hrc hrc₂
  have hηH : ηH ∈ Icc 0 π := by
    change 0 ≤ π - 2 * χ ∧ π - 2 * χ ≤ π
    exact ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
  have hηb : ηb ∈ Icc 0 π := ⟨by change 0 ≤ ηe + χ; linarith [hχ.1], hRegular.le⟩
  have hRadiusAnti : StrictAntiOn R (Icc 0 π) := by
    intro x hx y hy hxy
    have hCos := Real.strictAntiOn_cos hx hy hxy
    have hScale (η : ℝ) : osScale am (osPhaseProperTime am η) = am / 2 * (1 + cos η) :=
      (os_cycloid ham.ne' η).2
    change osScale am (osPhaseProperTime am y) * osSinChi rc <
      osScale am (osPhaseProperTime am x) * osSinChi rc
    rw [hScale x, hScale y]
    have hSum : 1 + cos y < 1 + cos x := by linarith
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hSum (by positivity)) (osSinChi_pos hrc)
  have hRadiusH : R ηH = 2 * osMass am rc := (os_explicit_surface_crossing_phase ham hrc hrc₂).2
  change (2 * osMass am rc < R ηb ↔ ηe < threshold) ∧
    (R ηb = 2 * osMass am rc ↔ ηe = threshold) ∧
    (R ηb < 2 * osMass am rc ↔ threshold < ηe)
  rw [← hRadiusH, hRadiusAnti.lt_iff_gt hηH hηb, hRadiusAnti.eq_iff_eq hηb hηH,
    hRadiusAnti.lt_iff_gt hηb hηH]
  change (ηe + χ < π - 2 * χ ↔ ηe < π - 3 * χ) ∧
    (π - 2 * χ = ηe + χ ↔ ηe = π - 3 * χ) ∧
    (π - 2 * χ < ηe + χ ↔ π - 3 * χ < ηe)
  exact ⟨⟨by intro h; linarith, by intro h; linarith⟩,
    ⟨by intro h; linarith, by intro h; linarith⟩,
    ⟨by intro h; linarith, by intro h; linarith⟩⟩

end Coelestis.GeneralRelativity
