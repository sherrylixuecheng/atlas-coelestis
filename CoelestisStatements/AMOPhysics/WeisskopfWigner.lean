import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# AM-07 · Weisskopf–Wigner decay and natural linewidth

Assume a normalized survival amplitude `c(t) = exp(-Γt/2 - iω₀t)` for elapsed time `t ≥ 0`,
with constant population decay rate `Γ > 0` and real angular frequency `ω₀`. Its population
decays as `exp(-Γt)`, with mean lifetime `1/Γ`. The squared modulus of its one-sided transform
with phase `exp(iωt)` has its maximum at `ω₀` and reaches half maximum at `ω₀ ± Γ/2`.
The full width at half maximum is `Γ` in angular-frequency units.

Factoring the Fourier integrand gives a complex exponential with negative real rate `-Γ/2`.
Mathlib's half-line integral evaluates the transform. Taking its squared modulus gives the
Lorentzian, whose peak and half-height follow from the nonnegative squared detuning.
Integrating the survival probability gives the mean lifetime.

The exponential model is a hypothesis. A microscopic atom–field dynamics derivation, corrections
to exponential decay, and other broadening mechanisms are outside this setting.
-/

namespace Coelestis.AMOPhysics

open Complex MeasureTheory Set

/-- Unnormalized power spectrum of the survival amplitude, using the positive Fourier phase. -/
noncomputable def weisskopfWignerSpectrum (c : ℝ → ℂ) (ω : ℝ) : ℝ :=
  ‖∫ t in Ioi (0 : ℝ), c t * Complex.exp ((ω : ℂ) * t * I)‖ ^ 2

/-- The phase-shifted amplitude is integrable on the positive half-line and its integral is
the reciprocal of `Γ/2 - i(ω - ω₀)`. -/
theorem weisskopfWigner_transform (c : ℝ → ℂ) (Γ ω₀ ω : ℝ) (hΓ : 0 < Γ)
    (hAmplitude : ∀ t : ℝ, 0 ≤ t →
      c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I)) :
    IntegrableOn (fun t : ℝ => c t * Complex.exp ((ω : ℂ) * t * I)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), c t * Complex.exp ((ω : ℂ) * t * I)) =
        1 / ((Γ : ℂ) / 2 - ((ω : ℂ) - ω₀) * I) := by
  sorry

/-- The survival population decays at rate `Γ`, twice the amplitude's decay rate. -/
theorem weisskopfWigner_survival (c : ℝ → ℂ) (Γ ω₀ : ℝ)
    (hAmplitude : ∀ t : ℝ, 0 ≤ t →
      c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖c t‖ ^ 2 = Real.exp (-Γ * t) := by
  sorry

/-- The one-sided power spectrum is a Lorentzian in angular frequency. -/
theorem weisskopfWignerSpectrum_eq (c : ℝ → ℂ) (Γ ω₀ ω : ℝ) (hΓ : 0 < Γ)
    (hAmplitude : ∀ t : ℝ, 0 ≤ t →
      c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I)) :
    weisskopfWignerSpectrum c ω = 1 / ((ω - ω₀) ^ 2 + Γ ^ 2 / 4) := by
  sorry

/-- The spectrum attains its maximum at zero detuning. -/
theorem weisskopfWignerSpectrum_le_peak (c : ℝ → ℂ) (Γ ω₀ ω : ℝ) (hΓ : 0 < Γ)
    (hAmplitude : ∀ t : ℝ, 0 ≤ t →
      c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I)) :
    weisskopfWignerSpectrum c ω ≤ weisskopfWignerSpectrum c ω₀ := by
  sorry

/-- Half maximum occurs exactly at the two frequencies separated by `Γ`. -/
theorem weisskopfWignerSpectrum_eq_half_peak_iff
    (c : ℝ → ℂ) (Γ ω₀ ω : ℝ) (hΓ : 0 < Γ)
    (hAmplitude : ∀ t : ℝ, 0 ≤ t →
      c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I)) :
    weisskopfWignerSpectrum c ω = weisskopfWignerSpectrum c ω₀ / 2 ↔
      ω = ω₀ - Γ / 2 ∨ ω = ω₀ + Γ / 2 := by
  sorry

/-- The mean lifetime, given by the integral of survival probability, is `1/Γ`. -/
theorem weisskopfWigner_mean_lifetime (c : ℝ → ℂ) (Γ ω₀ : ℝ) (hΓ : 0 < Γ)
    (hAmplitude : ∀ t : ℝ, 0 ≤ t →
      c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I)) :
    (∫ t in Ioi (0 : ℝ), ‖c t‖ ^ 2) = 1 / Γ := by
  sorry

end Coelestis.AMOPhysics
