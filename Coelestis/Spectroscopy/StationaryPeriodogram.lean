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

set_option maxHeartbeats 800000 in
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
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let F (ω : Ω) (p : ℝ × ℝ) :=
    demodulatedDipole D ν ω p.1 * conj (demodulatedDipole D ν ω p.2)
  have hSquare (ω : Ω) : (↑(‖∫ t, demodulatedDipole D ν ω t ∂μ‖ ^ 2) : ℂ) =
      ∫ p, F ω p ∂(μ.prod μ) := by
    rw [show (∫ p, F ω p ∂(μ.prod μ)) =
        (∫ t, demodulatedDipole D ν ω t ∂μ) *
          (∫ t, conj (demodulatedDipole D ν ω t) ∂μ) from
            integral_prod_mul (μ := μ) (ν := μ) (demodulatedDipole D ν ω)
              (fun t => conj (demodulatedDipole D ν ω t)),
      integral_conj]
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  have hPhase (t s : ℝ) :
      dipolePeriodogramPhase ν t * conj (dipolePeriodogramPhase ν s) =
        dipolePeriodogramPhase ν (t - s) := by
    simp only [dipolePeriodogramPhase, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change (∫ ω, (↑(‖∫ t, demodulatedDipole D ν ω t ∂μ‖ ^ 2) : ℂ) ∂P) = _
  rw [integral_congr_ae (ae_of_all P hSquare)]
  rw [integral_integral_swap (f := F) hJoint]
  apply integral_congr_ae
  filter_upwards with p
  have hPoint (ω : Ω) : F ω p = dipolePeriodogramPhase ν (p.1 - p.2) *
      (D ω p.1 * conj (D ω p.2)) := by
    rw [← hPhase]
    simp only [F, demodulatedDipole, map_mul]
    ring
  simp_rw [hPoint, integral_const_mul, hStationary]

theorem stationary_periodogram_phase_norm (ν t : ℝ) :
    ‖dipolePeriodogramPhase ν t‖ = 1 := by
  simp [dipolePeriodogramPhase, Complex.norm_exp]

end Coelestis.Spectroscopy
