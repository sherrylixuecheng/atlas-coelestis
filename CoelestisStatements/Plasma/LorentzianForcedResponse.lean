import CoelestisStatements.Plasma.LorentzianKineticVolterra
import Mathlib

/-!
# PL-08 · Resolvent for arbitrary free-streaming density

For a Lorentzian equilibrium, rescale the density by exp(a t).
The rescaled memory is a double primitive K of the rescaled density.
The derivative of sin(ω(t−s)) K'(s) + ω cos(ω(t−s)) K(s) recovers
the forcing against the sine kernel. This gives the causal resolvent
without differentiating the initial free-streaming profile.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.Plasma

noncomputable def lorentzianSineKernel (a ω u : ℝ) : ℂ :=
  ((Real.exp (-a*u) * Real.sin (ω*u) : ℝ) : ℂ)

/-- Exact inversion on the positive time axis, including ω = 0. -/
theorem lorentzian_forced_response (ρ g : ℝ → ℂ) (a ω : ℝ)
    (hr : Continuous ρ) (hg : Continuous g)
    (h : ∀ u : ℝ, 0 ≤ u → ρ u = g u +
      ∫ s in (0 : ℝ)..u, (-(ω : ℂ)^2) * ((u-s : ℝ) : ℂ) *
        (Real.exp (-a*(u-s)) : ℂ) * ρ s) (t : ℝ) (ht : 0 ≤ t) :
    ρ t = g t - (ω : ℂ) * ∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * g s := by
  sorry

end Coelestis.Plasma
