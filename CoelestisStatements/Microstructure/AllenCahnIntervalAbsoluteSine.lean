import PDE.Analysis.Fourier.SineSeries.IntervalReflection

/-!
# MK-14 · Continuous representatives of absolutely summable real sine modes

An absolutely summable Fourier sequence with opposite coefficients at
opposite frequencies and imaginary coefficients reconstructs a
continuous real odd function on the period-two circle. The normalized
interval profile has zero endpoint values. Conversely, the Fourier
coefficients of a continuous real odd circle profile are the
imaginary sine integrals over the positive unit interval.

This links the frozen-source remainder and the Laplacian heat-mode
estimates to the fixed-time Dirichlet inverse.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

/-- An absolutely summable odd imaginary coefficient family has a
continuous real odd Fourier representative. -/
theorem allenCahn_interval_absolute_sine_reconstruction (c : ℤ → ℂ)
    (hc : Summable (fun k => ‖c k‖))
    (hOdd : ∀ k, c (-k) = -c k) (hReal : ∀ k, conj (c k) = -c k) :
    ∃ U : C(AddCircle (2 : ℝ), ℂ), AddCircle.fourierCoeff U = c ∧
      (∀ x, U (-x) = -U x) ∧ ∀ x, (U x).im = 0 := by
  sorry

/-- The Fourier coefficient of a continuous real odd profile is its
normalized unit-interval sine moment multiplied by minus i. -/
theorem allenCahn_interval_real_odd_sine_moment (U : C(AddCircle (2 : ℝ), ℂ))
    (hOdd : ∀ x, U (-x) = -U x) (hReal : ∀ x, (U x).im = 0) (k : ℤ) :
    AddCircle.fourierCoeff U k =
      -Complex.I * (∫ x in (0 : ℝ)..1, (U (x : AddCircle (2 : ℝ))).re *
        Real.sin ((k : ℝ) * Real.pi * x) : ℝ) := by
  sorry

end Coelestis.Microstructure
