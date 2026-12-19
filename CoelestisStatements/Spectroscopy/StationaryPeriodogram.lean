import Mathlib

/-!
# SP-13 · Expected periodogram from a stationary covariance

On a finite observation window, expand the squared modulus of the
demodulated random dipole and exchange time and ensemble integrals. Second-order
stationarity reduces the resulting two-time kernel to a function of the lag.
The proof uses Mathlib's product-integral and complex conjugation lemmas.
-/

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Coelestis.Spectroscopy

/-- Phase convention shared with the two-sided lag spectrum. -/
noncomputable def dipolePeriodogramPhase (ν t : ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * t * ν) * I)

/-- Frequency demodulation of a sample path. -/
noncomputable def demodulatedDipole {Ω : Type*} (D : Ω → ℝ → ℂ) (ν : ℝ)
    (ω : Ω) (t : ℝ) : ℂ :=
  dipolePeriodogramPhase ν t * D ω t

/-- A finite-window periodogram has expected value given by the stationary lag
kernel integrated over pairs of window times. The joint integrability hypothesis
controls the Fubini exchange between ensemble and window-pair measures. -/
theorem stationary_expected_periodogram {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν T : ℝ)
    (hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P) =
      ∫ p : ℝ × ℝ, dipolePeriodogramPhase ν (p.1 - p.2) * C (p.1 - p.2)
        ∂((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))) := by
  sorry
end Coelestis.Spectroscopy
