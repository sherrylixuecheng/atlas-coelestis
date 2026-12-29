import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
import CoelestisStatements.VibrationRotation.FranckCondon
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# SP-06 · Exact finite-wave-number density response of the one-dimensional oscillator

For a native normalized one-dimensional harmonic oscillator, the positive-phase
density operator multiplies the ground-state wavefunction by exp(i q x).
Here q is a wave number, so the physical momentum transfer is ℏ q. The actual
Hermite matrix element follows by Fourier transformation of the Gaussian
derivatives. Squaring gives a Poisson distribution with mean
λ = (q ξ)²/2 and ξ² = ℏ/(mω).

The native Hermite states exhaust the one-dimensional Hilbert space. Their
density-response measure includes the elastic line at zero energy, and its
first energy moment is ℏ²q²/(2m). The normalized one-quantum channel also
recovers the long-wavelength dipole oscillator strength. The setting is a
single continuum oscillator in its ground state.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.OneDimension Constants MeasureTheory Filter Topology
open scoped ENNReal FourierTransform

namespace Coelestis.Spectroscopy

/-- Ground-state wavefunction after the positive-phase momentum transfer. -/
def harmonicKickWavefunction (Q : HarmonicOscillator) (q x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * Q.eigenfunction 0 x

/-- Fourier matrix element against the actual normalized n-th Hermite eigenfunction. -/
def harmonicKickFormFactor (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction n x) * harmonicKickWavefunction Q q x

/-- Mean excitation number of a ground-state plane-wave kick. -/
def harmonicKickScale (Q : HarmonicOscillator) (q : ℝ) : ℝ := (q * Q.ξ) ^ 2 / 2

/-- Spectral probability of the n-th transition, including the elastic line n=0. -/
def harmonicKickProbability (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) : ℝ :=
  ‖harmonicKickFormFactor Q q n‖ ^ 2

/-- Energy-transfer measure of the actual density response. -/
def harmonicDensityResponse (Q : HarmonicOscillator) (q : ℝ) : Measure ℝ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (harmonicKickProbability Q q n) •
    Measure.dirac (Q.eigenValue n - Q.eigenValue 0))

/-- The normalized native Hermite eigenstates form a complete family in the one-dimensional
oscillator Hilbert space. -/
theorem harmonic_kick_native_completeness (Q : HarmonicOscillator) :
    (Submodule.span ℂ
      (Set.range (fun n => OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)))).topologicalClosure = ⊤ := by
  sorry

/-- The kicked wavefunction is a native unit Hilbert vector, and the integral is its
actual Hilbert-space matrix element. -/
theorem harmonic_kick_hilbert_matrix_element (Q : HarmonicOscillator) (q : ℝ) :
    ∃ h : OneDimension.HilbertSpace.MemHS (harmonicKickWavefunction Q q), ‖OneDimension.HilbertSpace.mk h‖ = 1 ∧
      ∀ n : ℕ,
        inner ℂ (OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)) (OneDimension.HilbertSpace.mk h) =
          harmonicKickFormFactor Q q n := by
  sorry

/-- The exact signed-phase Hermite matrix element for any real wave number. -/
theorem harmonic_kick_form_factor (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    harmonicKickFormFactor Q q n =
      (Real.exp (-(harmonicKickScale Q q) / 2) : ℂ) *
        (Complex.I * ((q * Q.ξ : ℝ) : ℂ)) ^ n /
        (Real.sqrt (2 ^ n * (n.factorial : ℝ)) : ℂ) := by
  sorry

/-- The complete spectral line weights are Poisson and the measure has unit mass and the
physical recoil energy as its first moment. -/
theorem harmonic_kick_response_f_sum (Q : HarmonicOscillator) (q : ℝ) :
    (∀ n : ℕ, harmonicKickProbability Q q n =
      Real.exp (-(harmonicKickScale Q q)) * (harmonicKickScale Q q) ^ n / n.factorial) ∧
    HasSum (harmonicKickProbability Q q) 1 ∧
    HasSum (fun n => (Q.eigenValue n - Q.eigenValue 0) * harmonicKickProbability Q q n)
      ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) ∧
    harmonicDensityResponse Q q Set.univ = 1 ∧
    (∫⁻ E, ENNReal.ofReal E ∂(harmonicDensityResponse Q q)) =
      ENNReal.ofReal ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) := by
  sorry

/-- After extracting the wave-number square, the one-quantum channel approaches dimensionless
dipole oscillator strength one. -/
theorem harmonic_kick_dipole_limit (Q : HarmonicOscillator) :
    Tendsto (fun q : ℝ => (2 * Q.m / (ℏ : ℝ) ^ 2) *
      (Q.eigenValue 1 - Q.eigenValue 0) * (harmonicKickProbability Q q 1 / q ^ 2))
      (𝓝[≠] 0) (𝓝 1) := by
  sorry

end Coelestis.Spectroscopy
