import CoelestisStatements.MaterialsResponse.BlochWallCoercivitySharpness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PDE.Spaces.Sobolev.Boundary.Trace.HalfLine.Core
import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-!
# MR-22 · Nonattainment of the native Bloch-wall threshold

For a nonzero real whole-space H¹ variation orthogonal to the actual
translation mode, the quadratic energy is strictly above the optimal
threshold κ² times its squared L² mass. Equality would force the
adjoint preimages of corrected compact approximants to converge in L²
to the scaled wall image while their first derivatives converge to zero.
A uniform pointwise bound then identifies that image as zero.

The statement concerns native weak H¹ and the actual quadratic form.
-/

set_option autoImplicit false
open Filter MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Topology ENNReal

namespace Coelestis.MaterialsResponse

/-- The whole-line Bloch-wall quadratic threshold is strict on nonzero orthogonal native H¹ data. -/
theorem blochWall_H1_threshold_nonattainment (U : H1Space 1) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hU : U ≠ 0)
    (hOrth : blochWallH1Pairing U α κ c = 0) :
    κ ^ 2 * blochWallH1Mass U < blochWallH1Square U α κ c := by
  sorry

end Coelestis.MaterialsResponse
