import CoelestisStatements.AMOPhysics.WeisskopfWignerExponentialMemory
import CoelestisStatements.Plasma.LorentzianEquilibriumMemory

/-!
# AM-07 · Causal memory from a resonant Lorentzian bath

A normalized Lorentzian distribution on the whole real detuning axis
gives the exponential memory kernel by Fourier transformation. For
a given real solution of the causal Volterra amplitude equation,
the integrated lag satisfies a first-order auxiliary equation. This
yields the exponential Markov approximation with error at most
(2γ/λ) for positive loss rate γ and bath width λ.

The continuum density and real resonant amplitude equation are inputs.
The full detuning axis, and therefore the exact kernel, are model
assumptions. Microscopic reduction and trajectory existence are
separate steps. For structured-reservoir context see Garraway (1997),
DOI 10.1103/PhysRevA.55.2290.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.AMOPhysics

/-- The real causal bath kernel with a unit-area positive-lag normalization. -/
noncomputable def weisskopfWignerLorentzianBathKernel (width τ : ℝ) : ℝ :=
  width * (∫ ω : ℝ, Complex.exp (-(Complex.I * τ) * (ω : ℂ)) *
    Coelestis.Elasticity.pnLorentzianSlope width ω).re

/-- Positive lags of the whole-axis spectral kernel have the exponential form. -/
theorem weisskopfWigner_lorentzian_bath_kernel (width τ : ℝ)
    (hWidth : 0 < width) (hτ : 0 ≤ τ) :
    weisskopfWignerLorentzianBathKernel width τ = width * Real.exp (-width * τ) := by
  sorry

/-- A supplied causal Volterra solution for the resonant Lorentzian continuum
obeys the same quantitative Markov bound as the auxiliary trajectory. -/
theorem weisskopfWigner_lorentzian_bath_markov_error (γ width T : ℝ) (c : ℝ → ℝ)
    (hγ : 0 < γ) (hWidth : 0 < width) (hCont : Continuous c) (hc0 : c 0 = 1)
    (hc : ∀ u ∈ Icc 0 T, HasDerivAt c
      (-γ * ∫ s in (0 : ℝ)..u, weisskopfWignerLorentzianBathKernel width (u - s) * c s) u)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    |c t - Real.exp (-γ * t)| ≤ 2 * γ / width := by
  sorry

end Coelestis.AMOPhysics
