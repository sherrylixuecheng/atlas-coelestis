import Coelestis.AMOPhysics.WeisskopfWignerLorentzianBath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Positive-frequency Lorentzian memory kernel (AM-07 supplement)

A resonant bath of width `width` and carrier angular frequency `carrier`
retains detunings above `-carrier`. The original kernel scale is retained,
so truncation removes a computable fraction of its spectral weight.
The Fourier phase is complex on the truncated domain. Splitting the
whole-axis transform gives a uniform error bounded by the omitted mass,
with equality at zero lag. On any finite time window this controls the
error of the causal convolution acting on a given continuous amplitude.
The dipole coupling and the Volterra equation for the microscopic atom
and field are outside this model.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.AMOPhysics

/-- The physical-frequency spectral kernel in detuning coordinates. The frequency
zero endpoint has Lebesgue measure zero. No renormalization follows the cutoff. -/
noncomputable def weisskopfWignerPositiveFrequencyKernel (width carrier τ : ℝ) : ℂ :=
  (width : ℂ) * ∫ ω : ℝ in Ioi (-carrier),
    Complex.exp (-(Complex.I * τ) * (ω : ℂ)) *
      Coelestis.Elasticity.pnLorentzianSlope width ω

private lemma lorentzian_slope_scaled (width ω : ℝ) (hWidth : 0 < width) :
    width / (Real.pi * (width ^ 2 + ω ^ 2)) =
      (Real.pi * width)⁻¹ * (1 + (width⁻¹ * ω) ^ 2)⁻¹ := by
  have hden : Real.pi * (width ^ 2 + ω ^ 2) ≠ 0 := by positivity
  have hscale : 1 + (width⁻¹ * ω) ^ 2 ≠ 0 := by positivity
  field_simp [hWidth.ne', Real.pi_ne_zero, hden, hscale]

private lemma lorentzian_slope_integrable (width : ℝ) (hWidth : 0 < width) :
    Integrable (fun ω : ℝ => width / (Real.pi * (width ^ 2 + ω ^ 2))) := by
  simp_rw [lorentzian_slope_scaled width _ hWidth]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hWidth.ne')).const_mul _

private lemma lorentzian_slope_Ioi (width carrier : ℝ) (hWidth : 0 < width) :
    (∫ ω : ℝ in Ioi (-carrier), width / (Real.pi * (width ^ 2 + ω ^ 2))) =
      1 / 2 + Real.arctan (carrier / width) / Real.pi := by
  simp_rw [lorentzian_slope_scaled width _ hWidth]
  rw [integral_const_mul,
    integral_comp_mul_left_Ioi (fun ω : ℝ => (1 + ω ^ 2)⁻¹) _ (inv_pos.mpr hWidth),
    integral_Ioi_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul, mul_neg, Real.arctan_neg]
  rw [show width⁻¹ * carrier = carrier / width by ring]
  field_simp [hWidth.ne', Real.pi_ne_zero]
  ring

private lemma lorentzian_slope_Iic (width carrier : ℝ) (hWidth : 0 < width) :
    (∫ ω : ℝ in Iic (-carrier), width / (Real.pi * (width ^ 2 + ω ^ 2))) =
      1 / 2 - Real.arctan (carrier / width) / Real.pi := by
  have h := integral_add_compl (measurableSet_Ioi (a := -carrier))
    (lorentzian_slope_integrable width hWidth)
  rw [compl_Ioi, lorentzian_slope_Ioi width carrier hWidth] at h
  have hTotal : (∫ ω : ℝ, width / (Real.pi * (width ^ 2 + ω ^ 2))) = 1 := by
    simp_rw [lorentzian_slope_scaled width _ hWidth]
    rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hWidth)]
    field_simp [hWidth.ne', Real.pi_ne_zero]
  rw [hTotal] at h
  linarith

private lemma lorentzian_phase_norm (width τ ω : ℝ) (hWidth : 0 < width) :
    ‖Complex.exp (-(Complex.I * τ) * (ω : ℂ)) *
      Coelestis.Elasticity.pnLorentzianSlope width ω‖ =
        width / (Real.pi * (width ^ 2 + ω ^ 2)) := by
  rw [norm_mul, Coelestis.Elasticity.pnLorentzianSlope, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ width / (Real.pi * (width ^ 2 + ω ^ 2)))]
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma lorentzian_phase_continuous (width τ : ℝ) (hWidth : 0 < width) :
    Continuous (fun ω : ℝ => Complex.exp (-(Complex.I * τ) * (ω : ℂ)) *
      Coelestis.Elasticity.pnLorentzianSlope width ω) := by
  unfold Coelestis.Elasticity.pnLorentzianSlope
  have hDen : Continuous (fun ω : ℝ => Real.pi * (width ^ 2 + ω ^ 2)) := by fun_prop
  have hDenNe (ω : ℝ) : Real.pi * (width ^ 2 + ω ^ 2) ≠ 0 :=
    (mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg (pow_pos hWidth 2) (sq_nonneg ω))).ne'
  have hRatio : Continuous (fun ω : ℝ => width / (Real.pi * (width ^ 2 + ω ^ 2))) :=
    continuous_const.div hDen hDenNe
  exact (by fun_prop : Continuous (fun ω : ℝ => Complex.exp (-(Complex.I * τ) * ω))).mul
    (Complex.continuous_ofReal.comp hRatio)

private lemma positive_frequency_continuous (width carrier : ℝ) (hWidth : 0 < width) :
    Continuous (weisskopfWignerPositiveFrequencyKernel width carrier) := by
  unfold weisskopfWignerPositiveFrequencyKernel
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ω : ℝ => width / (Real.pi * (width ^ 2 + ω ^ 2)))
  · exact fun τ => (lorentzian_phase_continuous width τ hWidth).aestronglyMeasurable
  · exact fun τ => ae_of_all _ fun ω => (lorentzian_phase_norm width τ ω hWidth).le
  · exact (lorentzian_slope_integrable width hWidth).integrableOn
  · exact ae_of_all _ fun ω => by fun_prop

/-- At zero lag the kernel equals the retained spectral weight times the width. -/
theorem weisskopfWigner_positive_frequency_zero (width carrier : ℝ) (hWidth : 0 < width) :
    weisskopfWignerPositiveFrequencyKernel width carrier 0 =
      ((width * (1 / 2 + Real.arctan (carrier / width) / Real.pi) : ℝ) : ℂ) := by
  simp only [weisskopfWignerPositiveFrequencyKernel, Complex.ofReal_zero, mul_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, Coelestis.Elasticity.pnLorentzianSlope]
  rw [integral_complex_ofReal, lorentzian_slope_Ioi width carrier hWidth, Complex.ofReal_mul]

/-- The whole-axis exponential approximates the positive-frequency kernel with
an error at most the missing zero-lag mass, uniformly in nonnegative lag. -/
theorem weisskopfWigner_positive_frequency_error
    (width carrier τ : ℝ) (hWidth : 0 < width) (hCarrier : 0 < carrier) (hτ : 0 ≤ τ) :
    ‖weisskopfWignerPositiveFrequencyKernel width carrier τ -
      (weisskopfWignerLorentzianBathKernel width τ : ℂ)‖ ≤
      width * (Real.arctan (width / carrier) / Real.pi) := by
  let f (ω : ℝ) := Complex.exp (-(Complex.I * τ) * (ω : ℂ)) *
    Coelestis.Elasticity.pnLorentzianSlope width ω
  have hNorm (ω : ℝ) : ‖f ω‖ = width / (Real.pi * (width ^ 2 + ω ^ 2)) :=
    lorentzian_phase_norm width τ ω hWidth
  have hInt : Integrable f :=
    (lorentzian_slope_integrable width hWidth).mono'
      (lorentzian_phase_continuous width τ hWidth).aestronglyMeasurable
      (ae_of_all _ fun ω => (hNorm ω).le)
  have hFourier : (∫ ω : ℝ, f ω) = (Real.exp (-width * τ) : ℂ) := by
    simpa only [f, Complex.ofReal_one, mul_one, abs_one] using
      Coelestis.Plasma.lorentzian_streaming_transform width 1 τ hWidth hτ
  have hSplit := integral_add_compl (measurableSet_Ioi (a := -carrier)) hInt
  rw [compl_Ioi, hFourier] at hSplit
  have hCutoff :
      weisskopfWignerPositiveFrequencyKernel width carrier τ -
        (weisskopfWignerLorentzianBathKernel width τ : ℂ) =
        -(width : ℂ) * (∫ ω : ℝ in Iic (-carrier), f ω) := by
    rw [weisskopfWigner_lorentzian_bath_kernel width τ hWidth hτ, Complex.ofReal_mul, ← hSplit]
    unfold weisskopfWignerPositiveFrequencyKernel
    change (width : ℂ) * (∫ ω : ℝ in Ioi (-carrier), f ω) -
      (width : ℂ) * ((∫ ω : ℝ in Ioi (-carrier), f ω) +
        (∫ ω : ℝ in Iic (-carrier), f ω)) = _
    ring
  rw [hCutoff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWidth]
  apply mul_le_mul_of_nonneg_left _ hWidth.le
  calc
    ‖∫ ω : ℝ in Iic (-carrier), f ω‖ ≤
        ∫ ω : ℝ in Iic (-carrier), ‖f ω‖ := norm_integral_le_integral_norm f
    _ = Real.arctan (width / carrier) / Real.pi := by
      simp_rw [hNorm]
      rw [lorentzian_slope_Iic width carrier hWidth,
        show width / carrier = (carrier / width)⁻¹ by field_simp,
        Real.arctan_inv_of_pos (div_pos hCarrier hWidth)]
      field_simp [Real.pi_ne_zero]

/-- At any finite time, replacing the physical-frequency kernel by the whole-axis
one changes its convolution against a supplied bounded amplitude by at most
the duration times the amplitude bound times the spectral-tail bound. -/
theorem weisskopfWigner_positive_frequency_memory_error
    (width carrier t bound : ℝ) (c : ℝ → ℂ) (hWidth : 0 < width) (hCarrier : 0 < carrier)
    (ht : 0 ≤ t) (hCont : Continuous c) (hBound : ∀ s ∈ Icc 0 t, ‖c s‖ ≤ bound) :
    ‖(∫ s in (0 : ℝ)..t, weisskopfWignerPositiveFrequencyKernel width carrier (t - s) * c s) -
      (∫ s in (0 : ℝ)..t, (weisskopfWignerLorentzianBathKernel width (t - s) : ℂ) * c s)‖ ≤
      t * bound * (width ^ 2 / (Real.pi * carrier)) := by
  let f (s : ℝ) := weisskopfWignerPositiveFrequencyKernel width carrier (t - s) * c s
  let g (s : ℝ) := (weisskopfWignerLorentzianBathKernel width (t - s) : ℂ) * c s
  have hf : IntervalIntegrable f volume 0 t :=
    (((positive_frequency_continuous width carrier hWidth).comp
      (continuous_const.sub continuous_id)).mul hCont).intervalIntegrable 0 t
  have hg : IntervalIntegrable g volume 0 t := by
    have hExp : Continuous (fun s : ℝ =>
        ((width * Real.exp (-width * (t - s)) : ℝ) : ℂ) * c s) := by fun_prop
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    apply hExp.continuousOn.congr
    intro s hs
    simp [g, weisskopfWigner_lorentzian_bath_kernel width (t - s) hWidth (sub_nonneg.mpr hs.2)]
  have hSmall : width * (Real.arctan (width / carrier) / Real.pi) ≤
      width ^ 2 / (Real.pi * carrier) := by
    calc
      _ ≤ width * ((width / carrier) / Real.pi) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.arctan_le_self (div_nonneg hWidth.le hCarrier.le))
            Real.pi_pos.le) hWidth.le
      _ = _ := by field_simp [hCarrier.ne', Real.pi_ne_zero]
  change ‖(∫ s in (0 : ℝ)..t, f s) - (∫ s in (0 : ℝ)..t, g s)‖ ≤ _
  rw [← intervalIntegral.integral_sub hf hg]
  calc
    _ ≤ (width ^ 2 / (Real.pi * carrier) * bound) * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le ht] at hs
      have hPoint := weisskopfWigner_positive_frequency_error width carrier (t - s)
        hWidth hCarrier (sub_nonneg.mpr hs.2)
      change ‖weisskopfWignerPositiveFrequencyKernel width carrier (t - s) * c s -
        (weisskopfWignerLorentzianBathKernel width (t - s) : ℂ) * c s‖ ≤ _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hPoint.trans hSmall) (hBound s ⟨hs.1.le, hs.2⟩)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [sub_zero, abs_of_nonneg ht]; ring

end Coelestis.AMOPhysics
