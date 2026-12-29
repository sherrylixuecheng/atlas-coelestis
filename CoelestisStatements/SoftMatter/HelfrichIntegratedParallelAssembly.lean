import Mathlib.Analysis.Calculus.ParametricIntegral
import CoelestisStatements.SoftMatter.HelfrichParallelSurface

/-!
# PS-20 · Integrated Helfrich variation along parallel surfaces

On the fixed finite original-area measure, let the two measurable principal
curvatures have a common essential bound. The offset parameter is a uniform
outward normal displacement. Near zero both principal stretches are positive.
The rational density and its offset derivative are bounded on the compact box
of allowed curvature values and small offsets. This justifies moving the
derivative under the integral. The Gaussian modulus drops out of the result.

The theorem uses the prescribed principal-chart area and curvature laws of
a parallel offset. The construction of an embedded parallel surface, the
pressure-volume term, and spatially varying normal displacements lie outside
this result. Catalogue parent PS-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Set Filter
open scoped Topology

/-- The integrated surface energy is differentiable at zero uniform normal
displacement. Its first variation integrates the local density derivative
and is independent of the Gaussian modulus. -/
theorem helfrich_integrated_parallel_hasDerivAt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (M : ℝ) (hM : 0 ≤ M) (hCurv : ∀ᵐ x ∂μ, |a x| ≤ M ∧ |b x| ≤ M)
    (κ κG c₀ σ : ℝ) :
    HasDerivAt (fun t => ∫ x, helfrichParallelDensity κ κG c₀ σ (a x) (b x) t ∂μ)
      (∫ x, (a x + b x) * (σ + κ / 2 * (c₀ ^ 2 - (a x - b x) ^ 2)) -
        2 * κ * c₀ * a x * b x ∂μ) 0 := by
  sorry

end Coelestis.SoftMatter
