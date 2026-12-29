import CoelestisStatements.AMOPhysics.WeisskopfWignerGlobalContinuumAssembly
import CoelestisStatements.AMOPhysics.WeisskopfWignerLorentzianBath
import CoelestisStatements.Plasma.LorentzianEquilibriumMemory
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

/-- The explicit spectral measure has the stated total coupling mass
and the actual complex kernel is the normalized retarded exponential. -/
theorem weisskopfWigner_actual_lorentzian_spectral_kernel (γ width : ℝ)
    (hγ : 0 < γ) (hWidth : 0 < width) :
    (weisskopfWignerActualLorentzianSpectralMeasure γ width).real univ = γ * width ∧
    ∀ u : ℝ, 0 ≤ u →
      weisskopfWignerSpectralKernel (weisskopfWignerActualLorentzianSpectralMeasure γ width) u =
        (γ * width * Real.exp (-width * u) : ℝ) := by
  sorry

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
  sorry

end Coelestis.AMOPhysics
