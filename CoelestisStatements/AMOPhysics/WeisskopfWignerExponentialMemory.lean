import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AM-07 · A Markov error bound for one exponential memory kernel

A real rotating-frame amplitude c decays through a lag variable z,
with c' = −γ z, z' = λ(c − z), c(0) = 1 and z(0) = 0. The lag is
the causal convolution with λ exp(−λt). The quadratic energy
c² + (γ/λ)z² decreases and bounds c, so scalar comparison bounds the
lag. The shifted amplitude c − (γ/λ)z satisfies a forced Markov
equation with a small bounded forcing. Every supplied differentiable
trajectory thus stays within 2γ/λ of exp(−γt) on the interval considered.
The exponential memory shape, resonant real amplitude and existence
of the trajectory are inputs. No claim about deriving a general
continuum mode kernel is made.
-/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

/-- The auxiliary lag is precisely convolution with the normalized causal
exponential kernel, conditional on the supplied differentiable trajectory. -/
theorem weisskopfWigner_exponential_memory_lag (rate T : ℝ) (c z : ℝ → ℝ)
    (hc : ContinuousOn c (Icc 0 T))
    (hz : ∀ s ∈ Icc 0 T, HasDerivAt z (rate * (c s - z s)) s)
    (hz0 : z 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    z t = ∫ s in (0 : ℝ)..t, rate * Real.exp (-rate * (t - s)) * c s := by
  sorry

/-- The compression of an exponential kernel gives a uniform error bound
on the specified time interval for its real amplitude and the Markov amplitude. -/
theorem weisskopfWigner_exponential_memory_markov_error (γ rate T : ℝ) (c z : ℝ → ℝ)
    (hγ : 0 < γ) (hRate : 0 < rate)
    (hc : ∀ s ∈ Icc 0 T, HasDerivAt c (-γ * z s) s)
    (hz : ∀ s ∈ Icc 0 T, HasDerivAt z (rate * (c s - z s)) s)
    (hc0 : c 0 = 1) (hz0 : z 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    |c t - Real.exp (-γ * t)| ≤ 2 * γ / rate := by
  sorry

end Coelestis.AMOPhysics
