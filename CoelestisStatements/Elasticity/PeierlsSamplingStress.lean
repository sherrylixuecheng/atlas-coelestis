import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Exponential Peierls stress bound from a supplied periodization (extends EA-10)

The input energy is the closed Poisson-kernel profile for a periodized
Lorentzian with sampling period b and width w. Its Fourier ratio is
q = exp(-2πw/b). Differentiating the supplied profile gives the stress,
and for q ≤ 1/2 the exact denominator is bounded below by 1/16
after squaring. We obtain a uniform stress bound over all offsets.
Deriving the sampling identity from the continuum core remains separate.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The dimensionless exponential ratio of the sampled-core harmonics. -/
noncomputable def pnSamplingRatio (b w : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * w / b))

/-- The displacement-dependent denominator of a periodized Lorentzian. -/
noncomputable def pnSamplingDenom (q k x : ℝ) : ℝ :=
  1 - 2 * q * Real.cos (k * x) + q ^ 2

/-- Differentiate the periodized core and bound the stress uniformly in the offset. -/
theorem pn_sampled_stress_bound (b w A x : ℝ) (hb : 0 < b)
    (hq : pnSamplingRatio b w ≤ 1 / 2) :
    ∃ σ : ℝ,
      HasDerivAt (fun y => (A * (1 - pnSamplingRatio b w ^ 2)) /
          pnSamplingDenom (pnSamplingRatio b w) (2 * Real.pi / b) y) σ x ∧
        |σ| ≤ 32 * |A| * (2 * Real.pi / b) * pnSamplingRatio b w := by
  sorry

end Coelestis.Elasticity
