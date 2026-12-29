import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# AM-07 · Underdamped evolution with one exponential memory kernel

In the real resonant exponential-kernel model, let the memory rate be
`2d > 0` and let `γ(2d) = d² + ω²` with `ω > 0`. The amplitude and
the auxiliary lag solving `c′ = -γ z`, `z′ = 2d(c - z)` with initial data
`(1,0)` then have a damped sinusoidal form. The weighted sum of squares
of the differences of two trajectories is nonincreasing, giving
uniqueness on every supplied forward time interval. The exponential
memory model is an input rather than a microscopic continuum derivation.
-/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

/-- The real underdamped amplitude with vanishing initial derivative. -/
noncomputable def weisskopfWignerOscillatoryAmplitude (d ω t : ℝ) : ℝ :=
  Real.exp (-d * t) * (Real.cos (ω * t) + d / ω * Real.sin (ω * t))

/-- The auxiliary exponential memory lag for the underdamped solution. -/
noncomputable def weisskopfWignerOscillatoryLag (d ω t : ℝ) : ℝ :=
  Real.exp (-d * t) * ((2 * d / ω) * Real.sin (ω * t))

/-- The explicit amplitude and lag satisfy the two first-order memory equations. -/
theorem weisskopfWigner_oscillatory_memory_solves (d ω γ : ℝ) (hω : 0 < ω)
    (hDisp : γ * (2 * d) = d ^ 2 + ω ^ 2) (t : ℝ) :
    HasDerivAt (weisskopfWignerOscillatoryAmplitude d ω)
      (-γ * weisskopfWignerOscillatoryLag d ω t) t ∧
    HasDerivAt (weisskopfWignerOscillatoryLag d ω)
      ((2 * d) * (weisskopfWignerOscillatoryAmplitude d ω t -
        weisskopfWignerOscillatoryLag d ω t)) t := by
  sorry

/-- The damped sinusoid is unique among classical forward trajectories with the given initial data. -/
theorem weisskopfWigner_oscillatory_memory_unique (d ω γ T : ℝ) (c z : ℝ → ℝ)
    (hd : 0 < d) (hω : 0 < ω) (hγ : 0 < γ) (hDisp : γ * (2 * d) = d ^ 2 + ω ^ 2)
    (hc : ∀ s ∈ Icc 0 T, HasDerivAt c (-γ * z s) s)
    (hz : ∀ s ∈ Icc 0 T, HasDerivAt z ((2 * d) * (c s - z s)) s)
    (hc₀ : c 0 = 1) (hz₀ : z 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    c t = weisskopfWignerOscillatoryAmplitude d ω t ∧
      z t = weisskopfWignerOscillatoryLag d ω t := by
  sorry

end Coelestis.AMOPhysics
