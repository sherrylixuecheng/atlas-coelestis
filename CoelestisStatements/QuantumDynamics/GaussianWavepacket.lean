import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian wavepacket dynamics for a quadratic potential (QD-15)

In one continuum spatial dimension, use units with mass and ℏ equal to one.
The wavepacket is exp(a(t)(x-q(t))² + i p(t)(x-q(t)) + g(t)), where
the centre q and momentum p are real, the width coefficient a has negative
real part and g combines the logarithmic amplitude and phase. At any fixed
time, κ, b and c are the real coefficients of V(x) = κ x²/2 + b x + c.

The pointwise Schrödinger equation at that time is equivalent to Hamilton's
equations for (q,p), a Riccati equation for a and the scalar equation for g.
The proof differentiates the ansatz, cancels its nonzero exponential and
compares the three powers of x-q. This scalar result does not assert
global existence of the parameter ODE or uniqueness in a Hilbert space.
-/

namespace Coelestis.QuantumDynamics

open Complex

/-- Gaussian with real position and momentum and complex width and log amplitude. -/
noncomputable def gaussianWavepacket (q p : ℝ) (a g : ℂ) (x : ℝ) : ℂ :=
  exp (a * ((x : ℂ) - q) ^ 2 + I * p * ((x : ℂ) - q) + g)

/-- Exact scalar Schrödinger dynamics within the differentiable Gaussian ansatz. -/
theorem gaussianWavepacket_schrodinger_iff (q p : ℝ → ℝ) (a g : ℝ → ℂ)
    (t qdot pdot κ b c : ℝ) (adot gdot : ℂ)
    (hq : HasDerivAt q qdot t) (hp : HasDerivAt p pdot t)
    (ha : HasDerivAt a adot t) (hg : HasDerivAt g gdot t) (hDecay : (a t).re < 0) :
    (∀ x : ℝ, I * deriv (fun s => gaussianWavepacket (q s) (p s) (a s) (g s) x) t =
      -(1 / 2 : ℂ) * deriv (deriv (gaussianWavepacket (q t) (p t) (a t) (g t))) x +
        ((κ : ℂ) * (x : ℂ) ^ 2 / 2 + b * (x : ℂ) + c) *
          gaussianWavepacket (q t) (p t) (a t) (g t) x) ↔
    qdot = p t ∧ pdot = -(κ * q t + b) ∧
      I * adot = (κ : ℂ) / 2 - 2 * (a t) ^ 2 ∧
      I * gdot = -(a t) - (p t : ℂ) ^ 2 / 2 + (κ : ℂ) * (q t : ℂ) ^ 2 / 2 +
        b * (q t : ℂ) + c := by
  sorry

end Coelestis.QuantumDynamics
