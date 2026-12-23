import Coelestis.AMOPhysics.FanoOpticalAbsorption

/-!
# AM-52 · Non-affine bands and the optical Fano profile (part of AM-28)

Subtract the on-shell density in the channel integral. A bounded secant
slope at the observation point dominates the remaining integrand even as
the imaginary regulator vanishes. The real shift is the explicit
subtracted integral plus the flat-band logarithm. No affine fit or
constant-width approximation is made. The optical drive is proportional
to the real coupling as in FanoOpticalAbsorption.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

noncomputable def fanoBandShift (a b x : ℝ) (g : ℝ → ℝ) : ℝ :=
  fanoFlatShift a b (g x) x + ∫ u in a..b, (g u - g x) / (x - u)

set_option maxHeartbeats 800000 in
theorem fano_band_boundary (a b x L : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) (hL : 0 ≤ L)
    (hs : ∀ u ∈ Icc a b, |g u - g x| ≤ L * |x - u|) :
    Tendsto (fun r : ℝ => ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 ((fanoBandShift a b x g : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  have hab : a ≤ b := (ha.trans hb).le
  let z (r : ℝ) : ℂ := (x : ℂ) + (r : ℂ) * I
  let D (r u : ℝ) : ℂ := z r - (u : ℂ)
  let remainder (r u : ℝ) : ℂ := ((g u - g x : ℝ) : ℂ) / D r u
  let slope (u : ℝ) : ℝ := (g u - g x) / (x - u)
  let bandMeasure : Measure ℝ := volume.restrict (Ioc a b)
  have hRe (r u : ℝ) : (D r u).re = x - u := by simp [D, z]
  have hIm (r u : ℝ) : (D r u).im = r := by simp [D, z]
  have hDen (r : ℝ) (hr : 0 < r) (u : ℝ) : D r u ≠ 0 := by
    have him := hIm r u
    intro hzero
    rw [hzero, Complex.zero_im] at him
    exact hr.ne' him.symm
  have hCD (r : ℝ) : Continuous (D r) := by
    dsimp only [D]
    fun_prop
  have hCR (r : ℝ) (hr : 0 < r) : Continuous (remainder r) :=
    (Complex.continuous_ofReal.comp (hg.sub continuous_const)).div (hCD r) (hDen r hr)
  have hPoint (u : ℝ) :
      Tendsto (fun r => remainder r u) (𝓝[>] 0) (𝓝 (slope u : ℂ)) := by
    by_cases hu : u = x
    · subst u
      simp [remainder, slope]
    have hDlim : Tendsto (fun r => D r u) (𝓝[>] 0) (𝓝 ((x - u : ℝ) : ℂ)) := by
      have hC : Continuous (fun r => D r u) := by dsimp only [D, z]; fun_prop
      simpa [D, z, Complex.ofReal_sub] using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    have hne : ((x - u : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hu))
    have hConst : Tendsto (fun _ : ℝ => ((g u - g x : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((g u - g x : ℝ) : ℂ)) := tendsto_const_nhds
    have hQuotient : Tendsto (fun r => ((g u - g x : ℝ) : ℂ) / D r u)
        (𝓝[>] 0) (𝓝 (((g u - g x : ℝ) : ℂ) / ((x - u : ℝ) : ℂ))) := hConst.div hDlim hne
    simpa only [remainder, slope, Complex.ofReal_div] using hQuotient
  have hMeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (remainder r) bandMeasure := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (hCR r hr).aestronglyMeasurable
  have hBound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂bandMeasure, ‖remainder r u‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc a b))]
      with u hu
    have hNorm : |x - u| ≤ ‖D r u‖ := by
      rw [← hRe r u]
      exact Complex.abs_re_le_norm _
    have hRatio : |x - u| / ‖D r u‖ ≤ 1 :=
      (div_le_one (norm_pos_iff.mpr (hDen r hr u))).2 hNorm
    calc
      ‖remainder r u‖ = |g u - g x| / ‖D r u‖ := by
        simp only [remainder, norm_div, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ L * |x - u| / ‖D r u‖ :=
        div_le_div_of_nonneg_right (hs u (Ioc_subset_Icc_self hu)) (norm_nonneg _)
      _ ≤ L := by rw [mul_div_assoc]; exact mul_le_of_le_one_right hL hRatio
  have hIntegrable : Integrable (fun _ => L) bandMeasure := integrableOn_const measure_Ioc_lt_top.ne
  have hRlim : Tendsto (fun r => ∫ u in a..b, remainder r u) (𝓝[>] 0)
      (𝓝 ((∫ u in a..b, slope u : ℝ) : ℂ)) := by
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => L) hMeas hBound hIntegrable (Eventually.of_forall hPoint)
    simpa only [intervalIntegral.integral_of_le hab, integral_complex_ofReal, bandMeasure]
      using h
  have hSplit (r : ℝ) (hr : 0 < r) :
      (∫ u in a..b, (g u : ℂ) / (z r - u)) =
        (∫ u in a..b, remainder r u) + fanoFlatSelfEnergy a b (g x) (z r) := by
    have hConstant : Continuous (fun u => (g x : ℂ) / D r u) :=
      continuous_const.div (hCD r) (hDen r hr)
    unfold fanoFlatSelfEnergy
    rw [← intervalIntegral.integral_add ((hCR r hr).intervalIntegrable a b)
      (hConstant.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    dsimp only [remainder, D]
    rw [← add_div, Complex.ofReal_sub, sub_add_cancel]
  have hsum := hRlim.add (fano_flat_self_energy_boundary a b (g x) x ha hb)
  have hShift :
      ((∫ u in a..b, slope u : ℝ) : ℂ) +
        ((fanoFlatShift a b (g x) x : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I) =
          (fanoBandShift a b x g : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I := by
    simp only [fanoBandShift, Complex.ofReal_add, slope]
    ring
  rw [hShift] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (hSplit r hr).symm

theorem fano_band_optical_profile (a b E d t x L : ℝ) (c : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hcont : Continuous c) (hx : c x ≠ 0) (ht : t ≠ 0)
    (hL : 0 ≤ L) (hs : ∀ u ∈ Icc a b, |c u ^ 2 - c x ^ 2| ≤ L * |x - u|)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hc : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t)) :
    let Δ := fanoBandShift a b x (fun u => c u ^ 2)
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
      (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  let density (u : ℝ) := c u ^ 2
  let Δ := fanoBandShift a b x density
  let Γ := Real.pi * density x
  have hΓ : 0 < Γ := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hBoundary :
      Tendsto (fun r : ℝ => ∫ u in a..b, (density u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
        (𝓝[>] 0) (𝓝 ((Δ : ℂ) - (Γ : ℂ) * I)) :=
    fano_band_boundary a b x L density ha hb (hcont.pow 2) hL hs
  apply fano_optical_absorption a b E d t x Δ Γ c A ψ hΓ ht hd hc
  exact hBoundary

end Coelestis.AMOPhysics
