import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# SP-17 · Continuum autocorrelation and stochastic line-shape kernel

The energy-spectrum identity concerns a deterministic integrable complex signal, with
Fourier convention exp(-2πiνt). Its autocorrelation is convolution with the reflected
conjugate. For a Hermitian lag correlation the two-sided transform folds into
twice the real part of its positive-time spectrum. The separate Kubo result evaluates the half-variance in the Gaussian
dephasing model when the frequency covariance decays exponentially. The stationarity
limit of expected periodograms, the Gaussian characteristic function and the optical
linear-response derivation are outside these statements.

The proofs use the convolution theorem, reflection invariance of Lebesgue measure,
and an antiderivative of the exponentially decaying covariance weighted by the lag.
-/

namespace Coelestis.Spectroscopy

open Complex MeasureTheory
open scoped ComplexConjugate Convolution FourierTransform

/-- Whole-line autocorrelation of a complex dipole signal at lag `t`. -/
noncomputable def dipoleAutocorrelation (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, f s * star (f (s - t))

/-- The Fourier transform of the autocorrelation is the (nonnegative) squared Fourier
magnitude of an integrable deterministic signal. -/
theorem fourier_dipoleAutocorrelation {f : ℝ → ℂ} (hf : Integrable f) (ν : ℝ) :
    𝓕 (dipoleAutocorrelation f) ν = (↑(‖𝓕 f ν‖ ^ 2) : ℂ) := by
  let g : ℝ → ℂ := fun t => conj (f (-t))
  have hneg : Integrable (fun t => f (-t)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp
      hf.aestronglyMeasurable).2 hf
  have hg : Integrable g :=
    (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hneg
  have hcorr : dipoleAutocorrelation f =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ] g := by
    ext t
    simp [dipoleAutocorrelation, convolution_mul, g, neg_sub]
  have hfourier : 𝓕 g ν = conj (𝓕 f ν) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_conj]
    rw [← integral_neg_eq_self]
    congr 1
    funext t
    simp only [g, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, conj_I, neg_neg]
    congr 2
    push_cast
    ring
  rw [hcorr, Real.fourier_mul_convolution_eq hf hg, hfourier]
  exact_mod_cast Complex.mul_conj' (𝓕 f ν)

/-- For an integrable Hermitian lag correlation, the two-sided Fourier line shape is
twice the real part of its positive-time Fourier integral. -/
theorem fourier_hermitianCorrelation {C : ℝ → ℂ} (hC : Integrable C)
    (hHerm : ∀ t, C (-t) = conj (C t)) (ν : ℝ) :
    𝓕 C ν = (2 : ℂ) * ↑(∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t).re := by
  let g (t : ℝ) := Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t
  have hg : Integrable g := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ν) * I)) :=
      by fun_prop
    exact hC.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  have hreflect (t : ℝ) : g (-t) = conj (g t) := by
    simp only [g, hHerm, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, conj_I]
    congr 2
    push_cast
    ring
  have hnegative : (∫ t in Set.Iio (0 : ℝ), g t) =
      conj (∫ t in Set.Ioi (0 : ℝ), g t) := by
    have hchange := MeasurePreserving.setIntegral_preimage_emb
      (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Homeomorph.neg ℝ).measurableEmbedding g (Set.Iio 0)
    have hpreimage : (fun x : ℝ => -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by
      ext x
      simp
    rw [hpreimage] at hchange
    rw [← hchange, ← integral_conj]
    simp_rw [hreflect]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t, g t) = _
  have hpos : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  rw [← integral_add_compl hpos hg, Set.compl_Ioi, integral_Iic_eq_integral_Iio, hnegative]
  exact RCLike.add_conj _

/-- Half of the accumulated phase variance from an exponential frequency covariance
`Δ² exp(-s/τ)` at nonnegative lags, for observation time `t ≥ 0`. -/
theorem exponentialCovariance_phaseHalfVariance (Δ : ℝ) {τ t : ℝ}
    (hτ : 0 < τ) (ht : 0 ≤ t) :
    (∫ s in 0..t, (t - s) * (Δ ^ 2 * Real.exp (-s / τ))) =
      Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1) := by
  let F (s : ℝ) := Δ ^ 2 * τ * (s - t + τ) * Real.exp (-s / τ)
  have hderiv (s : ℝ) : HasDerivAt F ((t - s) * (Δ ^ 2 * Real.exp (-s / τ))) s := by
    have hlinear : HasDerivAt (fun x : ℝ => x - t + τ) 1 s :=
      ((hasDerivAt_id s).sub_const t).add_const τ
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x / τ))
        (Real.exp (-s / τ) * (-1 / τ)) s :=
      (((hasDerivAt_id s).neg).div_const τ).exp
    convert (hlinear.const_mul (Δ ^ 2 * τ)).mul hexp using 1
    field_simp [hτ.ne']
    ring
  have hcont : Continuous F := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont.continuousOn
    (fun s _ => hderiv s) ((by fun_prop : Continuous
      (fun s : ℝ => (t - s) * (Δ ^ 2 * Real.exp (-s / τ)))).intervalIntegrable _ _)]
  dsimp [F]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [hτ.ne']
  ring

end Coelestis.Spectroscopy
