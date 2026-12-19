import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# First-zero size broadening of a finite stack (SS-26)

A stack of N ≥ 2 identical planes scatters coherently with a common unit amplitude and
spacing d > 0. The finite geometric sum gives the normalized kinematic intensity.
At reciprocal Bragg centers the phase increment is an integer multiple of 2π. About
such a center the first zeros have offsets ±2π/(N d), and the intervening intensity
is positive. The derivative of q = 4π sin(α/2)/λ at α = 2θ gives the linearized
first-zero separation 2λ/(N d cos θ) in the angle α, measured in radians.

The proof uses chord lengths on the unit circle and the sign of sine between
successive zeros. The model uses a first-zero width with the size convention N d.
It omits FWHM calibration, strain and instrument broadening.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.SolidState

open scoped BigOperators

/-- Equal unit-amplitude contributions from the planes at positions j d. -/
def scherrerAmplitude (N : ℕ) (d q : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) ^ j

/-- Squared amplitude in units of the coherent peak intensity N². -/
def scherrerIntensity (N : ℕ) (d q : ℝ) : ℝ :=
  ‖scherrerAmplitude N d q‖ ^ 2 / (N : ℝ) ^ 2

/-- The geometric phase sum away from a coherent peak. -/
theorem scherrer_amplitude_eq (N : ℕ) (d q : ℝ)
    (hPhase : Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) ≠ 1) :
    scherrerAmplitude N d q =
      (Complex.exp (Complex.I * (((N : ℝ) * (q * d) : ℝ) : ℂ)) - 1) /
      (Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) - 1) := by
  sorry

/-- The normalized intensity in terms of the sine ratio wherever the denominator is nonzero. -/
theorem scherrer_intensity_eq (N : ℕ) (d q : ℝ) (hSin : Real.sin (q * d / 2) ≠ 0) :
    scherrerIntensity N d q =
      (Real.sin ((N : ℝ) * (q * d / 2)) ^ 2 / Real.sin (q * d / 2) ^ 2) /
        (N : ℝ) ^ 2 := by
  sorry

/-- An integer multiple of 2π in the phase increment leaves the phase sum unchanged. -/
theorem scherrer_amplitude_add_bragg (N : ℕ) (d q₀ δ : ℝ) (m : ℤ)
    (hBragg : q₀ * d = 2 * Real.pi * (m : ℝ)) :
    scherrerAmplitude N d (q₀ + δ) = scherrerAmplitude N d δ := by
  sorry

/-- At a Bragg center the normalized intensity is one and bounds the intensity everywhere. -/
theorem scherrer_peak (N : ℕ) (d q₀ : ℝ) (m : ℤ) (hN : 0 < N)
    (hBragg : q₀ * d = 2 * Real.pi * (m : ℝ)) :
    scherrerIntensity N d q₀ = 1 ∧ ∀ q : ℝ, scherrerIntensity N d q ≤ 1 := by
  sorry

/-- The nearest reciprocal zeros about a Bragg center bound an interval of positive intensity. -/
theorem scherrer_first_zeros (N : ℕ) (d q₀ : ℝ) (m : ℤ) (hN : 2 ≤ N) (hd : 0 < d)
    (hBragg : q₀ * d = 2 * Real.pi * (m : ℝ)) :
    let z := 2 * Real.pi / ((N : ℝ) * d)
    scherrerIntensity N d (q₀ + z) = 0 ∧ scherrerIntensity N d (q₀ - z) = 0 ∧
      ∀ δ : ℝ, |δ| < z → 0 < scherrerIntensity N d (q₀ + δ) := by
  sorry

/-- Scalar reciprocal transfer as a function of the scattering angle α = 2θ. -/
def scherrerTransfer (lam α : ℝ) : ℝ :=
  4 * Real.pi * Real.sin (α / 2) / lam

/-- Derivative in the scattering angle, evaluated at the Bragg angle θ. -/
theorem scherrer_hasDerivAt_transfer (lam θ : ℝ) :
    HasDerivAt (scherrerTransfer lam) (2 * Real.pi * Real.cos θ / lam) (2 * θ) := by
  sorry

/-- Intensity using the first-order transfer at α = 2θ and angular displacement δα. -/
def scherrerLinearizedIntensity (N : ℕ) (d lam θ δα : ℝ) : ℝ :=
  scherrerIntensity N d
    (scherrerTransfer lam (2 * θ) + deriv (scherrerTransfer lam) (2 * θ) * δα)

/-- The first zeros of the linearized profile and their separation in the angle 2θ. -/
theorem scherrer_linearized_width (N : ℕ) (d lam θ : ℝ) (m : ℤ)
    (hN : 2 ≤ N) (hd : 0 < d) (hlam : 0 < lam) (hcos : 0 < Real.cos θ)
    (hBragg : scherrerTransfer lam (2 * θ) * d = 2 * Real.pi * (m : ℝ)) :
    let a := lam / ((N : ℝ) * d * Real.cos θ)
    scherrerLinearizedIntensity N d lam θ a = 0 ∧
      scherrerLinearizedIntensity N d lam θ (-a) = 0 ∧
      (∀ δα : ℝ, |δα| < a → 0 < scherrerLinearizedIntensity N d lam θ δα) ∧
      a - (-a) = 2 * lam / ((N : ℝ) * d * Real.cos θ) := by
  sorry

end Coelestis.SolidState
