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
  let c := Real.sqrt (2 * (D : ℝ))
  have hc : c ^ 2 = 2 * (D : ℝ) := Real.sq_sqrt (by positivity)
  let d := v * ((t : ℝ) - s)
  have hm : HasLaw (c * ·) (gaussianReal (c * 0)
      (NNReal.mk (c ^ 2) (sq_nonneg _) * nnDist t.val s.val))
      (gaussianReal 0 (nnDist t.val s.val)) :=
    ⟨(by fun_prop), gaussianReal_map_const_mul c⟩
  have ha : HasLaw (d + ·) (gaussianReal (d + c * 0)
      (NNReal.mk (c ^ 2) (sq_nonneg _) * nnDist t.val s.val))
      (gaussianReal (c * 0) (NNReal.mk (c ^ 2) (sq_nonneg _) * nnDist t.val s.val)) := by
    refine ⟨(measurable_const.add measurable_id).aemeasurable, ?_⟩
    rw [gaussianReal_map_const_add, add_comm]
  have hD : NNReal.mk (c ^ 2) (sq_nonneg _) = 2 * D := by ext; simpa using hc
  have h := ha.fun_comp (hm.fun_comp (hB.hasLaw_sub t s))
  simpa only [mul_zero, add_zero, hD, d, c, Pi.sub_apply] using h

end Coelestis.Nonequilibrium
