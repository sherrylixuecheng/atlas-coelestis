import CoelestisStatements.SolidElectronic.EffectiveMassContinuumWindow
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

/-!
# BS-09 · Real-space identification for a band-limited Schwartz envelope

For a one-dimensional Schwartz envelope and Schwartz scalar potential,
Mathlib's Fourier transform uses cycles per unit length. A quadratic
dispersion `ε₀ + invMass * p² / 2` therefore corresponds to the position-space
operator `ε₀ - invMass * ∂² / (8π²)`. Multiplication by the potential becomes
convolution with its Fourier transform. If the Fourier envelope vanishes
off the retained interval, the full convolution agrees with the window
integral in `continuumEnvelopeAction`.

The theorem identifies the already projected scalar operator. Bloch
projection from a microscopic Hamiltonian and convergence of its
solutions are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open FourierTransform MeasureTheory Set
open scoped SchwartzMap Convolution

namespace Coelestis.SolidElectronic

/-- Position-space quadratic effective-mass action in cycles-frequency convention. -/
noncomputable def effectiveMassSchwartzAction (ε₀ invMass : ℝ) (V f : 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) :=
  (ε₀ : ℂ) • f -
    ((invMass : ℂ) / (2 * (2 * (Real.pi : ℂ)) ^ 2)) •
      SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f) +
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f V

/-- Fourier transformation identifies the real-space action with the projected window action. -/
theorem fourier_effectiveMassSchwartzAction (ε₀ invMass lo hi : ℝ) (V f : 𝓢(ℝ, ℂ))
    (hSupport : ∀ q ∉ Icc lo hi, (𝓕 f) q = 0) (p : ℝ) :
    (𝓕 (effectiveMassSchwartzAction ε₀ invMass V f)) p =
      continuumEnvelopeAction lo hi (envelopeDispersion ε₀ invMass) (↑(𝓕 V : 𝓢(ℝ, ℂ))) (↑(𝓕 f : 𝓢(ℝ, ℂ))) p := by
  sorry

end Coelestis.SolidElectronic
