import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-10 · Existence and uniqueness for the forced radial Graetz equation

For a continuous source f, integrate the weighted equation
−(r R′)′ = r(1−r²)f from a regular axis, then integrate the radial
gradient from the wall, where R vanishes. The apparent division by
r is removable because the accumulated source has derivative zero
at the axis. This constructs the Green inverse before spectral
analysis. Its compact self-adjoint realization and completeness of
the Graetz modes are separate.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Set MeasureTheory
open scoped Topology

/-- Weighted source accumulated from the axis. -/
noncomputable def graetzRadialAccumulation (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, graetzRadialWeight s * f s

/-- The Green inverse of the radial differential expression with zero wall data. -/
noncomputable def graetzRadialGreen (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in r..(1 : ℝ), graetzRadialAccumulation f s / s

/-- The accumulated weighted source has derivative `w(r) f(r)` for continuous `f`. -/
theorem graetz_accumulation_derivative (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (graetzRadialAccumulation f) (graetzRadialWeight r * f r) r := by
  have h : Continuous (fun s => graetzRadialWeight s * f s) := by
    unfold graetzRadialWeight
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The normalized accumulated source extends continuously through the axis. -/
theorem graetz_radial_source_quotient_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun s => graetzRadialAccumulation f s / s) := by
  let P := graetzRadialAccumulation f
  have hP0 : P 0 = 0 := by simp [P, graetzRadialAccumulation]
  have h0 : HasDerivAt P 0 0 := by
    simpa [P, graetzRadialWeight] using graetz_accumulation_derivative f hf 0
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun s =>
    (graetz_accumulation_derivative f hf s).continuousAt
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    rw [continuousAt_iff_punctured_nhds]
    change Filter.Tendsto (fun s => P s / s) _ (𝓝 (P 0 / 0))
    simpa only [slope_fun_def_field, hP0, sub_zero, div_zero] using h0.tendsto_slope
  · exact hP.continuousAt.div continuousAt_id hs

/-- The constructed profile solves the source equation and both boundary conditions. -/
theorem graetz_radial_green_solves (f : ℝ → ℝ) (hf : Continuous f) :
    graetzRadialGreen f 1 = 0 ∧ deriv (graetzRadialGreen f) 0 = 0 ∧
      ∀ r, HasDerivAt (fun s => s * deriv (graetzRadialGreen f) s)
        (-(graetzRadialWeight r * f r)) r := by
  let P := graetzRadialAccumulation f
  have hQ := graetz_radial_source_quotient_continuous f hf
  have hD (r : ℝ) : HasDerivAt (graetzRadialGreen f) (-(P r / r)) r :=
    intervalIntegral.integral_hasDerivAt_left (hQ.intervalIntegrable _ _)
      hQ.aestronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  refine ⟨by simp [graetzRadialGreen], by rw [(hD 0).deriv]; simp, fun r => ?_⟩
  have hFlux : (fun s => s * deriv (graetzRadialGreen f) s) = fun s => -(P s) := by
    funext s
    rw [(hD s).deriv, mul_neg]
    by_cases hs : s = 0
    · subst s
      simp [P, graetzRadialAccumulation]
    · rw [mul_div_cancel₀ _ hs]
  rw [hFlux]
  exact (graetz_accumulation_derivative f hf r).neg

/-- Any classical profile with the regular-axis flux and zero wall data
equals the Green inverse throughout the physical tube. -/
theorem graetz_radial_green_unique (f : ℝ → ℝ) (hf : Continuous f)
    (R J : ℝ → ℝ) (hR : ContinuousOn R (Icc 0 1)) (hWall : R 1 = 0) (hAxis : J 0 = 0)
    (hJ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt J (-(graetzRadialWeight r * f r)) r)
    (hFlux : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ R r ∧ J r = r * deriv R r) :
    ∀ r ∈ Icc (0 : ℝ) 1, R r = graetzRadialGreen f r := by
  let P := graetzRadialAccumulation f
  let S := graetzRadialGreen f
  have hSource : Continuous (fun s => graetzRadialWeight s * f s) := by
    unfold graetzRadialWeight
    fun_prop
  have hJval (r : ℝ) (hr : r ∈ Icc 0 1) : J r = -P r := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (fun x hx => hJ x (by
        rw [uIcc_of_le hr.1] at hx
        exact ⟨hx.1, hx.2.trans hr.2⟩)) (hSource.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, hAxis, sub_zero] at h
    exact h.symm
  have hQ := graetz_radial_source_quotient_continuous f hf
  have hD (r : ℝ) : HasDerivAt S (-(P r / r)) r :=
    intervalIntegral.integral_hasDerivAt_left (hQ.intervalIntegrable _ _)
      hQ.aestronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  have hW (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt (R - S) 0 r := by
    have hval : deriv R r = -(P r / r) := by
      have h := (hFlux r hr).2.symm.trans (hJval r ⟨hr.1.le, hr.2.le⟩)
      rw [← neg_div, eq_div_iff hr.1.ne']
      simpa [mul_comm] using h
    simpa only [hval, sub_self] using ((hFlux r hr).1.hasDerivAt.sub (hD r))
  have hWallS : S 1 = 0 := by simp [S, graetzRadialGreen]
  intro r hr
  change R r = S r
  rcases hr.2.eq_or_lt with hEq | hLt
  · rw [hEq, hWall, hWallS]
  have hCont : ContinuousOn (R - S) (Icc r 1) :=
    (hR.sub ((continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt).continuousOn)).mono
      (Icc_subset_Icc_left hr.1)
  have hDiff (s : ℝ) (hs : s ∈ Ioo r 1) : DifferentiableAt ℝ (R - S) s :=
    (hW s ⟨hr.1.trans_lt hs.1, hs.2⟩).differentiableAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (R - S) hLt hCont
    (fun s hs => (hDiff s hs).differentiableWithinAt)
  rw [(hW c ⟨hr.1.trans_lt hc.1, hc.2⟩).deriv, Pi.sub_apply, Pi.sub_apply,
    hWall, hWallS, zero_sub] at hslope
  have hEq' : (R r - S r) = 0 := by
    have hNonzero : 1 - r ≠ 0 := (sub_pos.mpr hLt).ne'
    have hNum := (div_eq_zero_iff.mp hslope.symm).resolve_right hNonzero
    linarith
  exact sub_eq_zero.mp hEq'

end Coelestis.ChemicalEngineering
