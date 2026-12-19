import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# EL-45 · Finite-track Cherenkov phase matching

A straight track of duration `2T` contributes a coherent superposition of
unit phasors at mismatch `k`. The exact Fourier amplitude of a uniformly
moving finite track in the radiation-zone approximation is a sinc,
and its squared normalized magnitude is the finite-track angular kernel.
The electromagnetic prefactor and the distributional long-track limit
of this kernel are separate steps.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- Coherent phase amplitude on a centered track, with detuning `k`. -/
noncomputable def cherenkovTrackAmplitude (T k : ℝ) : ℂ :=
  ∫ t in -T..T, Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)

/-- The finite-track phase amplitude is the Fourier transform of a rectangular track. -/
theorem cherenkov_track_amplitude (T k : ℝ) :
    cherenkovTrackAmplitude T k = ((2 * T * Real.sinc (k * T) : ℝ) : ℂ) := by
  sorry

/-- Phase-matched radiation from a finite straight track has a sinc-squared
angular factor, centered where `ω - κ v u = 0`. The polarization weight
`1-u²` corresponds to transverse projection of the track current. -/
theorem cherenkov_track_angular_kernel (T ω κ v u : ℝ) (hT : 0 < T) :
    (1 - u ^ 2) * ‖cherenkovTrackAmplitude T (ω - κ * v * u) / ((2 * T : ℝ) : ℂ)‖ ^ 2 =
      (1 - u ^ 2) * Real.sinc ((ω - κ * v * u) * T) ^ 2 := by
  sorry

end Coelestis.Electromagnetism
