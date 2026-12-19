import BosonicLean.Fock.Ladder
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# AM-26 · Principal quadratures of a single-mode squeezed vacuum

Use the Schrödinger representation in the principal quadrature frame, with
(X=x) and (P=-i\,d/dx\,/2), so that the vacuum variance is (1/4).
The real Gaussian wavefunction has inverse squared width (b=2e^{2r}).
Normalization and the second moment follow from the Gaussian integral and
the Gamma recurrence. Differentiation gives the conjugate quadrature's
second moment. The product saturates the canonical Robertson bound.

This is the centered, pure squeezed-vacuum case. It uses explicit wavefunctions
and does not construct the exponential squeeze operator on its Hilbert-space domain.
Separately, in the formal Fock model the Bogoliubov vacuum equation forces every
odd photon-number coefficient to vanish. The two representations are not
identified in this file.
-/

namespace Coelestis.AMOPhysics

open MeasureTheory Real Set

/-- Normalized real Gaussian envelope whose squared modulus is proportional to
`exp (-b * x²)` when `b > 0`. -/
noncomputable def squeezeGaussian (b x : ℝ) : ℝ :=
  √(1 / √(π / b)) * exp (-(b / 2) * x ^ 2)

/-- The two second moments, in the principal frame, of a centered real wavefunction.
The factor `1/4` in the derivative norm comes from `P = -i/2 · d/dx`. -/
noncomputable def squeezeXSecond (ψ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (x * ψ x) ^ 2

noncomputable def squeezePSecond (ψ : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, (deriv ψ x) ^ 2) / 4

/-- The Gaussian packet has unit norm for positive inverse squared width. -/
theorem squeezeGaussian_normalized (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, squeezeGaussian b x ^ 2) = 1 := by
  sorry

/-- The position mean vanishes. The momentum mean is also zero: its real
expectation integrand for a real envelope is identically zero. -/
theorem squeezeGaussian_xMean (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x * squeezeGaussian b x ^ 2) = 0 := by
  sorry

/-- The Gaussian with `b = 2 exp(2r)` is annihilated by the principal-frame
Bogoliubov annihilator `exp(r) X + i exp(-r) P`, using `P = -i/2 · d/dx`. -/
theorem squeezedVacuum_annihilation (r x : ℝ) :
    exp r * x * squeezeGaussian (2 * exp (2 * r)) x +
      (exp (-r) / 2) * deriv (squeezeGaussian (2 * exp (2 * r))) x = 0 := by
  sorry

/-- Variances of the centered Gaussian quadratures. -/
theorem squeezeGaussian_variances (b : ℝ) (hb : 0 < b) :
    squeezeXSecond (squeezeGaussian b) = 1 / (2 * b) ∧
      squeezePSecond (squeezeGaussian b) = b / 8 := by
  sorry

/-- In the principal frame the squeezed-vacuum quadrature variances are
`exp (-2r)/4` and `exp (2r)/4`. -/
theorem squeezedVacuum_variances (r : ℝ) :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * r))) = exp (-(2 * r)) / 4 ∧
      squeezePSecond (squeezeGaussian (2 * exp (2 * r))) = exp (2 * r) / 4 := by
  sorry

/-- The variance product saturates the squared canonical Robertson bound. -/
theorem squeezedVacuum_minimumUncertainty (r : ℝ) :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * r))) *
      squeezePSecond (squeezeGaussian (2 * exp (2 * r))) = 1 / 16 := by
  sorry

/-- Positive squeeze parameter lowers the first variance below the vacuum level
and increases the conjugate variance. -/
theorem squeezedVacuum_belowVacuum (r : ℝ) (hr : 0 < r) :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * r))) < 1 / 4 ∧
      1 / 4 < squeezePSecond (squeezeGaussian (2 * exp (2 * r))) := by
  sorry

open BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- For the one-mode Bogoliubov vacuum equation `(a + q a†) ψ = 0`
(`q = exp(i φ) tanh r` physically), every odd number-basis coefficient vanishes.
The assertion is about formal coefficients, so square-summability is not needed. -/
theorem bogoliubovVacuum_oddCoefficients (q : ℂ) (ψ : FormalFock Unit ℂ)
    (hψ : annihilate () ψ + q • create () ψ = 0) (k : ℕ) :
    ψ.coeff (Finsupp.single () (2 * k + 1)) = 0 := by
  sorry

end Coelestis.AMOPhysics
