import Coelestis.AMOPhysics.FanoConditionalPV

/-!
# AM-28 · A finite-band response outside the absolute-secant hypothesis

The coupling on the centered band `[-1, 1]` is the square root of one
plus an even logarithmic correction. Its symmetric principal value is
zero and its absolute subtracted secant diverges. The driven response
has raw midpoint absorption `1/π` with unit discrete drive and zero
continuum drive.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Any continuous even density has PV zero on the centered unit band. -/
private theorem fano_test_even_symmetric_pv (g : ℝ → ℝ)
    (heven : ∀ u : ℝ, g (-u) = g u) : fanoFiniteBandPV (-1) 1 0 g 0 := by
  let q (u : ℝ) := g u / ((0 : ℝ) - u)
  change Tendsto (fun s : ℝ => (∫ u in (-1 : ℝ)..0-s, q u) + ∫ u in 0+s..1, q u)
    (𝓝[>] 0) (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards with s
  have hreflect : (∫ u in (-1 : ℝ)..0-s, q u) = ∫ u in s..1, q (0-u) := by
    simpa only [zero_sub] using
      (intervalIntegral.integral_comp_sub_left (f := q) (a := s) (b := (1 : ℝ)) 0).symm
  have hneg : (∫ u in s..(1 : ℝ), q (0-u)) = -(∫ u in s..1, q u) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun u _ => by simp [q, heven, div_neg])
  simp only [hreflect, hneg, zero_add, neg_add_cancel]

/-- A continuous even spectral correction with logarithmically slow decay at zero. -/
private noncomputable def fanoTestLogWeight (u : ℝ) : ℝ :=
  if u = 0 then 0 else (1 + |Real.log u|)⁻¹

private theorem fano_test_log_weight_continuous : Continuous fanoTestLogWeight := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    rw [continuousAt_iff_punctured_nhds]
    have hneg : Tendsto (fun v : ℝ => -Real.log v) (𝓝[≠] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero
    have hden : Tendsto (fun v : ℝ => 1 + -Real.log v) (𝓝[≠] 0) atTop :=
      (tendsto_const_nhds (x := (1 : ℝ))).add_atTop hneg
    have hlim := hden.inv_tendsto_atTop
    simp only [fanoTestLogWeight, if_pos rfl]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsNE_zero.eventually_le_atBot 0]
      with v (hv : v ≠ 0) (hvlog : Real.log v ≤ 0)
    simp [fanoTestLogWeight, hv, abs_of_nonpos hvlog]
  · have hden : ContinuousAt (fun v : ℝ => 1 + |Real.log v|) u :=
      continuousAt_const.add (Real.continuousAt_log hu).abs
    have hinv := hden.inv₀ (by change 1 + |Real.log u| ≠ 0; positivity)
    apply hinv.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v (hv : v ≠ 0)
    simp [fanoTestLogWeight, hv]

private theorem fano_test_log_weight_nonneg (u : ℝ) : 0 ≤ fanoTestLogWeight u := by
  unfold fanoTestLogWeight
  split_ifs <;> positivity

private theorem fano_test_log_weight_even (u : ℝ) :
    fanoTestLogWeight (-u) = fanoTestLogWeight u := by
  simp [fanoTestLogWeight, Real.log_neg_eq_log]

/-- The branch yields the centered raw absorption for logarithmically varying coupling. -/
example : ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
    (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
      (r : ℂ) * I * A r -
        (∫ u in (-1 : ℝ)..1, (Real.sqrt (1 + fanoTestLogWeight u) : ℂ) * ψ r u) = 1 ∧
      ∀ u : ℝ, ((r : ℂ) * I - u) * ψ r u =
        (Real.sqrt (1 + fanoTestLogWeight u) : ℂ) * A r) ∧
    Tendsto (fun r => -(A r).im) (𝓝[>] 0) (𝓝 (1 / Real.pi)) := by
  let c (u : ℝ) := Real.sqrt (1 + fanoTestLogWeight u)
  let τ (_ : ℝ) : ℝ := 0
  have hc : Continuous c := Real.continuous_sqrt.comp
    (continuous_const.add fano_test_log_weight_continuous)
  have hc2 (u : ℝ) : c u ^ 2 = 1 + fanoTestLogWeight u :=
    Real.sq_sqrt (by linarith [fano_test_log_weight_nonneg u])
  have hc0 : c 0 = 1 := by simp [c, fanoTestLogWeight]
  have hcx : c 0 ≠ 0 := by simp [hc0]
  have hscc : fanoFiniteBandPV (-1) 1 0 (fun u => c u ^ 2) 0 :=
    fano_test_even_symmetric_pv _ (fun u => by simp only [hc2, fano_test_log_weight_even])
  have hsct : fanoFiniteBandPV (-1) 1 0 (fun u => c u * τ u) 0 := by
    simpa only [τ, mul_zero] using
      fano_test_even_symmetric_pv (fun _ => 0) (fun _ => rfl)
  obtain ⟨A, ψ, hsol, hlim⟩ := fano_general_drive_conditional_pv_zero_direct_profile
    (-1) 1 0 1 0 0 0 c τ (by norm_num) (by norm_num) hc continuous_const hcx rfl hscc hsct
  have hvalue : (1 : ℝ) ^ 2 * Real.pi / (0 ^ 2 + Real.pi ^ 2) = 1 / Real.pi := by
    field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨A, ψ, ?_, ?_⟩
  · simpa [τ, c] using hsol
  · simpa [hc0, τ, hvalue, sq, Real.pi_ne_zero] using hlim

/-- The absolute Dini secant is not integrable for the logarithmic fixture. -/
private theorem fano_test_log_weight_non_dini :
    ¬ IntervalIntegrable (fun u => ((1 + fanoTestLogWeight u) - (1 + fanoTestLogWeight 0)) /
      ((0 : ℝ) - u)) volume (-1) 1 := by
  intro hSecant
  let f (u : ℝ) : ℝ := fanoTestLogWeight u / u
  let F (u : ℝ) : ℝ := -Real.log (1 - Real.log u)
  have hsub : uIcc (0 : ℝ) 1 ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (by norm_num)
  have hInt : IntervalIntegrable f volume 0 1 := by
    convert (hSecant.mono_set hsub).neg using 1
    funext u
    simp [f, fanoTestLogWeight, Pi.neg_apply, div_neg]
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
      with u hu
    exact div_nonneg (fano_test_log_weight_nonneg u) hu.1.le
  have hneglog : Tendsto (fun u : ℝ => -Real.log u) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlog : Tendsto (fun u : ℝ => Real.log (1 - Real.log u)) (𝓝[>] 0) atTop := by
    simp only [sub_eq_add_neg]
    change Tendsto (Real.log ∘ fun u : ℝ => 1 + -Real.log u) (𝓝[>] 0) atTop
    exact Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hneglog)
  obtain ⟨s, (hs : 0 < s), hs1, hlarge⟩ := (show ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s ∧ s < 1 ∧ (∫ u in 0..1, f u) < Real.log (1 - Real.log s) from by
    filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)
      |>.filter_mono nhdsWithin_le_nhds,
      hlog.eventually (eventually_gt_atTop (∫ u in 0..1, f u))] with s hs hs1 hlarge
    exact ⟨hs, hs1, hlarge⟩).exists
  have hderiv : ∀ u ∈ uIcc s 1, HasDerivAt F (f u) u := by
    rw [uIcc_of_le hs1.le]
    intro u hu
    have hu0 : 0 < u := hs.trans_le hu.1
    have hulog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu.2
    have hden : 1 - Real.log u ≠ 0 := by linarith
    have hd := (((Real.hasDerivAt_log hu0.ne').const_sub 1).log hden).neg
    convert hd using 1
    simp only [f, fanoTestLogWeight, hu0.ne', if_false, abs_of_nonpos hulog, sub_eq_add_neg]
    field_simp [hu0.ne', hden] <;> ring
  have hsmallInt : IntervalIntegrable f volume s 1 :=
    hInt.mono_set (by
      rw [uIcc_of_le hs1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_left hs.le)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsmallInt
  have hval : F 1 - F s = Real.log (1 - Real.log s) := by simp [F]
  rw [hval] at hFTC
  have hbounded := intervalIntegral.integral_mono_interval hs.le hs1.le le_rfl hNonneg hInt
  rw [hFTC] at hbounded
  exact (not_lt_of_ge hbounded) hlarge

end Coelestis.AMOPhysics
