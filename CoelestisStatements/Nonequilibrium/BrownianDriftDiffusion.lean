import Mathlib.Probability.BrownianMotion.Basic

/-!
# NE-32 · Gaussian increment law for drift-diffusion from pre-Brownian motion

A pre-Brownian real process has centered Gaussian increments of variance
equal to the elapsed duration. Scaling the increment by sqrt(2D) and
adding deterministic drift v(t−s) gives the Gaussian law with mean v(t−s)
and variance 2D|t−s|. The law includes D=0, when the transition is deterministic.
-/

namespace Coelestis.Nonequilibrium

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The drift-diffusion increment has the Gaussian transition law. -/
theorem brownian_drift_diffusion_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (v : ℝ) (D s t : ℝ≥0) :
    HasLaw (fun ω => v * ((t : ℝ) - s) + Real.sqrt (2 * (D : ℝ)) * (B t ω - B s ω))
      (gaussianReal (v * ((t : ℝ) - s)) (2 * D * nnDist t.val s.val)) P := by
  sorry

end Coelestis.Nonequilibrium
