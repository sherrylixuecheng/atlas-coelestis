import Coelestis.AMOPhysics.WeisskopfWignerGlobalContinuumAssembly
import Coelestis.AMOPhysics.WeisskopfWignerLorentzianBath
import Coelestis.Plasma.LorentzianEquilibriumMemory
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AM-07 · Markov error for the actual full-line Lorentzian continuum

Use the centered Cauchy measure of positive width as the detuning
distribution, with total spectral mass equal to loss rate times
width. Its exact continuum kernel is the retarded exponential
with that mass at zero. The global spectral Volterra construction
supplies the normalized amplitude. Its real projection, lifted to
the complex plane, obeys the same normalized equation, so
forward-time uniqueness identifies the actual amplitude as real.

The verified resonant Lorentzian Markov estimate then bounds the
difference from the exponential amplitude by twice the loss rate
divided by the bath width, uniformly over nonnegative times. The
measure occupies the full real detuning line. A positive physical
frequency cutoff and a linewidth limit are separate.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Coelestis.AMOPhysics

/-- Centered Cauchy detuning law scaled to the squared-coupling mass
`γ width` for a Lorentzian bath of width `width`. -/
noncomputable def weisskopfWignerActualLorentzianSpectralMeasure
    (γ width : ℝ) : Measure ℝ :=
  ENNReal.ofReal (γ * width) • cauchyMeasure 0 (Real.toNNReal width)

private lemma actualLorentzian_isFinite (γ width : ℝ) :
    IsFiniteMeasure (weisskopfWignerActualLorentzianSpectralMeasure γ width) := by
  constructor
  rw [weisskopfWignerActualLorentzianSpectralMeasure, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

/-- The explicit spectral measure has the stated total coupling mass
and the actual complex kernel is the normalized retarded exponential. -/
theorem weisskopfWigner_actual_lorentzian_spectral_kernel (γ width : ℝ)
    (hγ : 0 < γ) (hWidth : 0 < width) :
    (weisskopfWignerActualLorentzianSpectralMeasure γ width).real univ = γ * width ∧
    ∀ u : ℝ, 0 ≤ u →
      weisskopfWignerSpectralKernel (weisskopfWignerActualLorentzianSpectralMeasure γ width) u =
        (γ * width * Real.exp (-width * u) : ℝ) := by
  have hMassNN : 0 ≤ γ * width := mul_nonneg hγ.le hWidth.le
  constructor
  · rw [measureReal_def, weisskopfWignerActualLorentzianSpectralMeasure, smul_apply, measure_univ,
      smul_eq_mul, mul_one, ENNReal.toReal_ofReal hMassNN]
  intro u hu
  let scale := Real.toNNReal width
  have hScale : (scale : ℝ) = width := Real.coe_toNNReal _ hWidth.le
  have hScale0 : scale ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hScale
    exact hWidth.ne' hScale.symm
  have hPDF (x : ℝ) :
      (cauchyPDFReal 0 scale x : ℂ) = Coelestis.Elasticity.pnLorentzianSlope width x := by
    unfold Coelestis.Elasticity.pnLorentzianSlope
    rw [cauchyPDFReal_def, hScale, sub_zero]
    apply congrArg (fun y : ℝ => (y : ℂ))
    rw [add_comm (x ^ 2) (width ^ 2)]
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  have hPDFTop : ∀ᵐ x ∂(volume : Measure ℝ), cauchyPDF 0 scale x < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  unfold weisskopfWignerSpectralKernel weisskopfWignerActualLorentzianSpectralMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal hMassNN,
    cauchyMeasure_of_scale_ne_zero 0 hScale0,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 scale) hPDFTop]
  have hIntegrand (x : ℝ) :
      (cauchyPDF 0 scale x).toReal • Complex.exp (-(I * (x : ℂ) * (u : ℂ))) =
        Complex.exp (-(I * (1 : ℝ) * (u : ℂ)) * (x : ℂ)) *
          Coelestis.Elasticity.pnLorentzianSlope width x := by
    have hArg : -(I * (x : ℂ) * (u : ℂ)) = -(I * (1 : ℝ) * (u : ℂ)) * (x : ℂ) := by
      push_cast
      ring
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hScale0 x).le,
      Complex.real_smul, hPDF, hArg, mul_comm]
  simp_rw [hIntegrand]
  rw [Coelestis.Plasma.lorentzian_streaming_transform width 1 u hWidth hu]
  simp [Complex.real_smul]

/-- The actual normalized continuum amplitude for the given Lorentzian
spectral measure is real at every forward time and satisfies the
quantitative Markov approximation without a supplied trajectory. -/
theorem weisskopfWigner_actual_lorentzian_markov_error (γ width : ℝ)
    (hγ : 0 < γ) (hWidth : 0 < width) :
    let μ := weisskopfWignerActualLorentzianSpectralMeasure γ width
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧ deriv c 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt c
        (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c s)) t) ∧
      (∀ t : ℝ, 0 ≤ t → c t = (c t).re) ∧
      (∀ t : ℝ, 0 ≤ t → ‖c t - (Real.exp (-γ * t) : ℂ)‖ ≤ 2 * γ / width) := by
  let μ := weisskopfWignerActualLorentzianSpectralMeasure γ width
  have : IsFiniteMeasure μ := actualLorentzian_isFinite γ width
  obtain ⟨c, hc, hc0, hInitial, hODE, hUnique, _⟩ :=
    weisskopfWigner_global_spectral_continuum_discretization μ
  let a (s : ℝ) := (c s).re
  let E (t s : ℝ) := γ * width * Real.exp (-width * (t - s))
  have ha : Continuous a := Complex.continuous_re.comp hc
  have hE (t : ℝ) : Continuous (fun s => (E t s : ℂ)) := by unfold E; fun_prop
  have hKernel := (weisskopfWigner_actual_lorentzian_spectral_kernel γ width hγ hWidth).2
  have hConvolution (b : ℝ → ℂ) (t : ℝ) (ht : 0 ≤ t) :
      (∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * b s) =
        ∫ s in (0 : ℝ)..t, (E t s : ℂ) * b s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht] using hs
    change weisskopfWignerSpectralKernel (weisskopfWignerActualLorentzianSpectralMeasure γ width)
      (t - s) * b s = (E t s : ℂ) * b s
    rw [hKernel (t - s) (sub_nonneg.mpr hs'.2)]
  have hAODE (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt a (-(∫ s in (0 : ℝ)..t, E t s * a s)) t := by
    have hC := hODE t ht
    rw [hConvolution c t ht] at hC
    have hProj := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
    refine hProj.congr_deriv ?_
    change (-(∫ s in (0 : ℝ)..t, (E t s : ℂ) * c s)).re =
      -(∫ s in (0 : ℝ)..t, E t s * a s)
    rw [Complex.neg_re]
    apply congrArg (fun x : ℝ => -x)
    have hIntegrable := ((hE t).mul hc).intervalIntegrable (μ := volume) 0 t
    calc
      _ = ∫ s in (0 : ℝ)..t, ((E t s : ℂ) * c s).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hIntegrable).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s _
        simp [Complex.mul_re, a]
  have haLift : Continuous (fun s => (a s : ℂ)) := Complex.continuous_ofReal.comp ha
  have hLiftODE (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => (a s : ℂ))
        (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * (a s : ℂ))) t := by
    have hLift := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hAODE t ht)
    refine hLift.congr_deriv ?_
    change ((-(∫ s in (0 : ℝ)..t, E t s * a s) : ℝ) : ℂ) =
      -(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * (a s : ℂ))
    rw [Complex.ofReal_neg, hConvolution (fun s => (a s : ℂ)) t ht]
    apply congrArg (fun z : ℂ => -z)
    rw [← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul]
  have ha0 : a 0 = 1 := by simp [a, hc0]
  have hEq : EqOn (fun s => (a s : ℂ)) c (Ici 0) :=
    hUnique _ haLift (by simp only [ha0, Complex.ofReal_one])
      (fun t ht => (hLiftODE t ht).hasDerivWithinAt)
  have hMarkovODE (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt a (-γ * ∫ s in (0 : ℝ)..t,
        weisskopfWignerLorentzianBathKernel width (t - s) * a s) t := by
    refine (hAODE t ht).congr_deriv ?_
    have hInt : (∫ s in (0 : ℝ)..t, E t s * a s) =
        γ * ∫ s in (0 : ℝ)..t, weisskopfWignerLorentzianBathKernel width (t - s) * a s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht] using hs
      change E t s * a s = γ * (weisskopfWignerLorentzianBathKernel width (t - s) * a s)
      rw [weisskopfWigner_lorentzian_bath_kernel width (t - s) hWidth (sub_nonneg.mpr hs'.2)]
      change γ * width * Real.exp (-width * (t - s)) * a s =
        γ * (width * Real.exp (-width * (t - s)) * a s)
      ring
    rw [hInt]
    ring
  refine ⟨c, hc, hc0, hInitial, hODE, fun t ht => (hEq ht).symm, ?_⟩
  intro t ht
  have h := weisskopfWigner_lorentzian_bath_markov_error γ width t a hγ hWidth ha ha0
    (fun u hu => hMarkovODE u hu.1) t ⟨ht, le_rfl⟩
  rw [← hEq (show t ∈ Ici (0 : ℝ) from ht), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

end Coelestis.AMOPhysics
