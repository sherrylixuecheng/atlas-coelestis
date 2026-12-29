import CoelestisStatements.AMOPhysics.WeisskopfWignerLorentzianBath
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

/-- At zero lag the kernel equals the retained spectral weight times the width. -/
theorem weisskopfWigner_positive_frequency_zero (width carrier : ℝ) (hWidth : 0 < width) :
    weisskopfWignerPositiveFrequencyKernel width carrier 0 =
      ((width * (1 / 2 + Real.arctan (carrier / width) / Real.pi) : ℝ) : ℂ) := by
  sorry

/-- The whole-axis exponential approximates the positive-frequency kernel with
an error at most the missing zero-lag mass, uniformly in nonnegative lag. -/
theorem weisskopfWigner_positive_frequency_error
    (width carrier τ : ℝ) (hWidth : 0 < width) (hCarrier : 0 < carrier) (hτ : 0 ≤ τ) :
    ‖weisskopfWignerPositiveFrequencyKernel width carrier τ -
      (weisskopfWignerLorentzianBathKernel width τ : ℂ)‖ ≤
      width * (Real.arctan (width / carrier) / Real.pi) := by
  sorry

/-- At any finite time, replacing the physical-frequency kernel by the whole-axis
one changes its convolution against a supplied bounded amplitude by at most
the duration times the amplitude bound times the spectral-tail bound. -/
theorem weisskopfWigner_positive_frequency_memory_error
    (width carrier t bound : ℝ) (c : ℝ → ℂ) (hWidth : 0 < width) (hCarrier : 0 < carrier)
    (ht : 0 ≤ t) (hCont : Continuous c) (hBound : ∀ s ∈ Icc 0 t, ‖c s‖ ≤ bound) :
    ‖(∫ s in (0 : ℝ)..t, weisskopfWignerPositiveFrequencyKernel width carrier (t - s) * c s) -
      (∫ s in (0 : ℝ)..t, (weisskopfWignerLorentzianBathKernel width (t - s) : ℂ) * c s)‖ ≤
      t * bound * (width ^ 2 / (Real.pi * carrier)) := by
  sorry

end Coelestis.AMOPhysics
