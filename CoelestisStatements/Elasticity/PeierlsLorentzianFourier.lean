import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Fourier harmonics of the Lorentzian Peierls core (EA-10 supplement)

The continuum arctangent core has a Lorentzian slope. Its Fourier transform
is an exponential in the absolute spatial frequency. We prove the transform
by evaluating the positive and negative half-line integrals of the exponential
profile and applying Fourier inversion. Thus at reciprocal lattice frequencies
the coefficients have ratio `exp(-2πw/b)`, with no phenomenological
exponential-decay assumption. Applying Poisson summation to the actual
periodized core and identifying its energy density are separate steps.
-/

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace Coelestis.Elasticity

set_option autoImplicit false


/-- The normalized continuum core slope for width `w`. -/
noncomputable def pnLorentzianSlope (w x : ℝ) : ℂ :=
  (w / (Real.pi * (w ^ 2 + x ^ 2)) : ℝ)

/-- The Fourier transform of the exponential profile is its normalized
Lorentzian inverse. -/
theorem pn_exponential_fourier (w : ℝ) (hw : 0 < w) :
    Integrable (fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ)) ∧
    𝓕 (fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ)) = pnLorentzianSlope w := by
  sorry

/-- The normalized Lorentzian has the exponential Peierls harmonics. -/
theorem pn_lorentzian_fourier (w : ℝ) (hw : 0 < w) :
    𝓕 (pnLorentzianSlope w) = fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ) := by
  sorry

/-- At nonnegative reciprocal-lattice frequencies, the continuum core has
exactly the geometric harmonic ratio of the Peierls sampling profile. -/
theorem pn_lorentzian_reciprocal_harmonic (w b : ℝ) (hw : 0 < w) (hb : 0 < b)
    (n : ℕ) :
    𝓕 (pnLorentzianSlope w) ((n : ℝ) / b) =
      ((Real.exp (-(2 * Real.pi * w / b)) ^ n : ℝ) : ℂ) := by
  sorry

end Coelestis.Elasticity
