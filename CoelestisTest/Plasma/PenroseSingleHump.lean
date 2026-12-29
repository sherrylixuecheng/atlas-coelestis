import Coelestis.Plasma.PenroseSingleHump

/-! Tests for PL-13's single-hump step. The Gaussian derivative `h(v) = -v e^{-v²}` is
single-humped about `0`; at `z = i` its mode is integrable with a real response, so every hypothesis
of `penrose_single_hump_response_nonpos` holds together. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter

private noncomputable def gaussH (v : ℝ) : ℝ := -v * Real.exp (-v ^ 2)

private noncomputable def gaussMode (v : ℝ) : ℂ := (gaussH v : ℂ) / ((v : ℂ) - Complex.I)

private lemma gauss_sub_I_ne (v : ℝ) : (v : ℂ) - Complex.I ≠ 0 := by
  intro hh
  have hi := congrArg Complex.im hh
  simp at hi

private lemma gaussMode_integrable : Integrable gaussMode := by
  have hc : Continuous gaussMode := by
    unfold gaussMode gaussH
    exact (by fun_prop : Continuous fun v : ℝ => ((-v * Real.exp (-v ^ 2) : ℝ) : ℂ)).div
      (by fun_prop) gauss_sub_I_ne
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have hd : |v| ≤ ‖(v : ℂ) - Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((v : ℂ) - Complex.I)
  have hdpos : 0 < ‖(v : ℂ) - Complex.I‖ := norm_pos_iff.mpr (gauss_sub_I_ne v)
  rw [gaussMode, norm_div, Complex.norm_real, gaussH, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _), div_le_iff₀ hdpos, neg_one_mul, mul_comm (Real.exp (-v ^ 2))]
  exact mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le

private lemma gaussMode_im (v : ℝ) : (gaussMode v).im = -v * Real.exp (-v ^ 2) / (v ^ 2 + 1) := by
  have hN : Complex.normSq ((v : ℂ) - Complex.I) = v ^ 2 + 1 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [gaussMode, Complex.div_im, hN]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, gaussH]
  ring

private lemma gaussMode_response_real : (∫ v, gaussMode v).im = 0 := by
  have him := integral_im gaussMode_integrable
  change (∫ v, (gaussMode v).im) = (∫ v, gaussMode v).im at him
  rw [← him]
  simp_rw [gaussMode_im]
  set F : ℝ → ℝ := fun v => -v * Real.exp (-v ^ 2) / (v ^ 2 + 1)
  have hodd : ∀ v, F (-v) = -F v := by intro v; simp only [F]; ring_nf
  have h1 : (∫ v, F (-v)) = ∫ v, F v := integral_neg_eq_self F (volume : Measure ℝ)
  simp_rw [hodd, integral_neg] at h1
  change (∫ v, F v) = 0
  linarith

/-! Non-vacuity: all hypotheses hold together for a nonzero single-humped profile. -/
example : (∫ v, gaussMode v).re ≤ 0 :=
  penrose_single_hump_response_nonpos gaussH 0
    (Eventually.of_forall fun v => by
      simp only [gaussH, sub_zero]
      nlinarith [Real.exp_pos (-v ^ 2), sq_nonneg v])
    Complex.I (by simp) gaussMode gaussMode_integrable
    (fun v => by rw [gaussMode]; field_simp [gauss_sub_I_ne v]) gaussMode_response_real

/-! Consequence: the Gaussian profile has no growing mode at `k = 1`. -/
example : ¬ ∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ v : ℝ, ((v : ℂ) - z) * f v = (gaussH v : ℂ)) ∧ (∫ v, f v) = (1 : ℂ) ^ 2 := by
  simpa using penrose_single_hump_no_growing_mode gaussH 0
    (Eventually.of_forall fun v => by
      simp only [gaussH, sub_zero]
      nlinarith [Real.exp_pos (-v ^ 2), sq_nonneg v]) 1 one_ne_zero

/-! Known answer: at `h = 1`, `v = 1`, `v₀ = 0`, `z = i` the weight is `1/2`. -/
example : ((((1 : ℝ) : ℂ)) / (((1 : ℝ) : ℂ) - Complex.I) *
    (1 + (((0 - Complex.I.re) / Complex.I.im : ℝ) : ℂ) * Complex.I)).re = 1 / 2 := by
  rw [penrose_single_hump_weight 1 1 0 Complex.I (by simp), Complex.normSq_apply]
  norm_num

end CoelestisTest.Plasma
