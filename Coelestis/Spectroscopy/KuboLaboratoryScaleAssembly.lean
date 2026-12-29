import Coelestis.Spectroscopy.KuboGaussianEnvelopeL1
import Coelestis.Spectroscopy.KuboModulationLimits
import Coelestis.Spectroscopy.KuboRelaxationLineShape

/-!
# SP-13 · Laboratory-frequency Kubo line shape

The two-sided Fourier transform of the exponential-Gaussian Kubo covariance is
the spectrum used by the continuous-path periodogram limit. For positive modulation
amplitude Δ and correlation time τ, change variables from laboratory lag t to
dimensionless lag s = σ t. The Fourier argument is in cycles per unit time, so a
dimensionless angular detuning x corresponds to (ω₀ + σ x) / (2π). The Jacobian
gives a factor σ in the normalized spectrum. Hermitian symmetry replaces the
two-sided integral with twice the real part of the positive-time response.

For slow modulation the scale σ is Δ. For fast modulation the scale σ is Δ²τ,
so unit dimensionless Lorentzian half-width corresponds to Δ²τ in angular
laboratory frequency. The two limits concern the spectrum of the supplied Kubo
model. Microscopic derivation of Gaussian frequency modulation and of the
weak-drive dipole model is outside the scope.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped FourierTransform Topology ComplexConjugate

namespace Coelestis.Spectroscopy

/-- The positive-lag phase after the change of units determines the full rescaled spectrum. -/
private lemma kubo_laboratory_spectrum_of_phase
    (ω₀ x : ℝ) {Δ τ σ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) (hσ : 0 < σ)
    (p : ℝ → ℝ)
    (hPhase : ∀ t : ℝ, 0 ≤ t → Δ ^ 2 * τ ^ 2 *
      (Real.exp (-t / τ) + t / τ - 1) = p (σ * t)) :
    σ • 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ((ω₀ + σ * x) / (2 * Real.pi)) =
      (2 : ℂ) * ↑(kuboResponse p x).re := by
  let ν := (ω₀ + σ * x) / (2 * Real.pi)
  let g (s : ℝ) := Complex.exp (↑(-x * s) * Complex.I) * ↑(Real.exp (-p s))
  have hC : Integrable (kuboCovarianceKernel ω₀ Δ τ) :=
    kubo_gaussian_envelope_integrable Δ τ ω₀ hΔ.ne' hτ
  have hHerm (t : ℝ) : kuboCovarianceKernel ω₀ Δ τ (-t) =
      conj (kuboCovarianceKernel ω₀ Δ τ t) := by
    simp only [kuboCovarianceKernel, kuboRelaxationEnvelope, abs_neg, map_mul,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, mul_neg,
      Complex.ofReal_neg, neg_mul]
  have hKernel (t : ℝ) (ht : 0 ≤ t) :
      Complex.exp (↑(-2 * Real.pi * t * ν) * Complex.I) * kuboCovarianceKernel ω₀ Δ τ t =
        g (σ * t) := by
    rw [kuboCovarianceKernel, kuboRelaxationEnvelope, abs_of_nonneg ht, hPhase t ht,
      ← mul_assoc, ← Complex.exp_add]
    have hAngle : -2 * Real.pi * t * ν + ω₀ * t = -x * (σ * t) := by
      dsimp [ν]
      field_simp [Real.pi_ne_zero]
      ring
    have hExponent :
        (↑(-2 * Real.pi * t * ν) : ℂ) * Complex.I + Complex.I * ↑(ω₀ * t) =
          (↑(-x * (σ * t)) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (↑(ω₀ * t) : ℂ), ← add_mul, ← Complex.ofReal_add, hAngle]
    rw [hExponent]
  have hIntegral :
      (∫ t in Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * t * ν) * Complex.I) *
        kuboCovarianceKernel ω₀ Δ τ t) = ∫ t in Ioi (0 : ℝ), g (σ * t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hKernel t ht.le
  have hScale : σ • (∫ t in Ioi (0 : ℝ), g (σ * t)) = kuboResponse p x := by
    simpa only [mul_zero, kuboResponse, g] using integral_comp_mul_left_Ioi' g 0 hσ
  change σ • 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν = _
  rw [fourier_hermitianCorrelation hC hHerm ν, hIntegral]
  simp only [Complex.real_smul] at hScale ⊢
  rw [← hScale]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  push_cast
  ring

/-- The laboratory spectrum with the slow-modulation frequency scale Δ. -/
theorem kubo_laboratory_spectrum_slow_scale
    (ω₀ x : ℝ) {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) :
    Δ • 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ((ω₀ + Δ * x) / (2 * Real.pi)) =
      (2 : ℂ) * ↑(kuboResponse (kuboSlowPhase (Δ * τ)) x).re := by
  apply kubo_laboratory_spectrum_of_phase ω₀ x hΔ hτ hΔ
  intro t _
  have hRatio : Δ * t / (Δ * τ) = t / τ := by
    field_simp [hΔ.ne', hτ.ne']
  unfold kuboSlowPhase
  rw [show -(Δ * t) / (Δ * τ) = -(t / τ) by rw [neg_div, hRatio], hRatio, neg_div]
  ring

/-- The laboratory spectrum with the motional-narrowing scale Δ²τ. -/
theorem kubo_laboratory_spectrum_fast_scale
    (ω₀ x : ℝ) {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) :
    (Δ ^ 2 * τ) • 𝓕 (kuboCovarianceKernel ω₀ Δ τ)
        ((ω₀ + (Δ ^ 2 * τ) * x) / (2 * Real.pi)) =
      (2 : ℂ) * ↑(kuboResponse (kuboFastPhase ((Δ * τ) ^ 2)) x).re := by
  apply kubo_laboratory_spectrum_of_phase ω₀ x hΔ hτ (mul_pos (sq_pos_of_pos hΔ) hτ)
  intro t _
  have hRatio : Δ ^ 2 * τ * t / (Δ * τ) ^ 2 = t / τ := by
    field_simp [hΔ.ne', hτ.ne']
  unfold kuboFastPhase
  rw [show -(Δ ^ 2 * τ * t) / (Δ * τ) ^ 2 = -t / τ by rw [neg_div, hRatio, neg_div]]
  have hLinear : Δ ^ 2 * τ ^ 2 * (t / τ) = Δ ^ 2 * τ * t := by
    field_simp [hτ.ne']
  rw [mul_sub, mul_add, hLinear]
  ring

/-- At fixed detuning in units of Δ, the normalized laboratory spectrum tends to a Gaussian. -/
theorem kubo_laboratory_spectrum_gaussian
    {Δ τ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n) (hτ : ∀ n, 0 < τ n)
    (ha : ∀ n, 1 ≤ Δ n * τ n) (hlim : Tendsto (fun n => Δ n * τ n) atTop atTop)
    (ω₀ x : ℝ) :
    Tendsto (fun n => Δ n • 𝓕 (kuboCovarianceKernel ω₀ (Δ n) (τ n))
        ((ω₀ + Δ n * x) / (2 * Real.pi))) atTop
      (𝓝 ((2 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2))) := by
  let f (z : ℂ) := (2 : ℂ) * (↑z.re : ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlimit := (hf.tendsto _).comp (kubo_slow_gaussian ha hlim x)
  rw [← kubo_gaussian_absorption]
  exact hlimit.congr' (Eventually.of_forall fun n =>
    (kubo_laboratory_spectrum_slow_scale ω₀ x (hΔ n) (hτ n)).symm)

/-- At fixed detuning in units of Δ²τ, the normalized laboratory spectrum tends to a
Lorentzian with unit angular half-width. -/
theorem kubo_laboratory_spectrum_lorentzian
    {Δ τ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n) (hτ : ∀ n, 0 < τ n)
    (hb : ∀ n, (Δ n * τ n) ^ 2 ≤ 1)
    (hlim : Tendsto (fun n => (Δ n * τ n) ^ 2) atTop (𝓝 0))
    (ω₀ x : ℝ) :
    Tendsto (fun n => (Δ n ^ 2 * τ n) • 𝓕 (kuboCovarianceKernel ω₀ (Δ n) (τ n))
        ((ω₀ + (Δ n ^ 2 * τ n) * x) / (2 * Real.pi))) atTop
      (𝓝 ((2 : ℂ) * ↑(1 / (1 + x ^ 2) : ℝ))) := by
  let f (y : ℝ) := (2 : ℂ) * (↑y : ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hB (n : ℕ) : (Δ n * τ n) ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos (mul_pos (hΔ n) (hτ n)), hb n⟩
  have hlimit := (hf.tendsto _).comp (kubo_fast_absorption hB hlim x)
  exact hlimit.congr' (Eventually.of_forall fun n =>
    (kubo_laboratory_spectrum_fast_scale ω₀ x (hΔ n) (hτ n)).symm)

end Coelestis.Spectroscopy
