import Mathlib
import CoelestisStatements.Electromagnetism.CherenkovFiniteTrack

/-!
# EL-44 · Charge conservation for a straight track with stationary endpoints

For a C¹ spacetime test function restricted to the track axis, integration
of its derivative along the uniform-motion segment gives the difference
of its endpoint values. The same charge stays at rest at the initial
endpoint before departure and at the final endpoint after arrival.
Adding those two temporal contributions cancels the track endpoint
terms, giving the weak continuity equation. A phase test on the moving
segment also gives its exact Fourier endpoint term.
-/

set_option autoImplicit false
open Set intervalIntegral
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The moving track alone has a departure and an arrival term in weak continuity. -/
theorem cherenkov_moving_track_endpoint_terms (ψ : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (q v T : ℝ) :
    q * (∫ t in -T..T, fderiv ℝ ψ (t, v * t) (1, v)) =
      q * (ψ (T, v * T) - ψ (-T, v * (-T))) := by
  sorry

/-- Stationary endpoint charge makes the complete finite straight track conserved. -/
theorem cherenkov_conserved_track_weak (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (q v T a b : ℝ)
    (hLeft : ψ (a, v * (-T)) = 0) (hRight : ψ (b, v * T) = 0) :
    q * (∫ t in a..(-T), fderiv ℝ ψ (t, v * (-T)) (1, 0)) +
      q * (∫ t in -T..T, fderiv ℝ ψ (t, v * t) (1, v)) +
      q * (∫ t in T..b, fderiv ℝ ψ (t, v * T) (1, 0)) = 0 := by
  sorry

/-- The Fourier transform of the moving part has the signed endpoint defect.
Multiplication by the detuning times i fixes the sign and normalization. -/
theorem cherenkov_fourier_track_endpoint_terms (T k : ℝ) :
    ((k : ℂ) * Complex.I) * cherenkovTrackAmplitude T k =
      Complex.exp (((k * T : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((k * (-T) : ℝ) : ℂ) * Complex.I) := by
  sorry

end Coelestis.Electromagnetism
