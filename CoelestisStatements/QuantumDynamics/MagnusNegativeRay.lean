import CoelestisStatements.QuantumDynamics.MagnusAntipodalLength
import Mathlib.Analysis.ODE.Gronwall

/-!
# QD-11 · Exclusion of the negative real ray

A nonzero vector trajectory with relative speed bounded by b cannot end
on the negative real ray through its initial value when the integral of
b is less than π. Backward Grönwall excludes zero crossings. Differentiating
the normalized trajectory removes the radial component and gives the sharp
speed bound. Applied to a solution acting on an eigenvector, this is the
spectral exclusion step for the Magnus logarithm.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace
namespace Coelestis.QuantumDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integral-relative-speed bound rules out any negative real
multiplier between the endpoints of a nonzero trajectory. -/
theorem magnus_no_negative_ray (f df : ℝ → E) (b : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t)
    (hC : ContinuousOn df (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, ‖df t‖ ≤ b t * ‖f t‖) (h0 : f 0 ≠ 0)
    (hπ : (∫ t in 0..T, b t) < Real.pi) :
    ∀ r : ℝ, r < 0 → f T ≠ r • f 0 := by
  sorry

/-- A differentiable linear propagator starting at the identity has no
nonpositive real eigenvalue while the integrated operator norm is below π. -/
theorem magnus_linear_evolution_no_nonpositive_eigenvalue
    (A P : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((A t).comp (P t)) t)
    (hId : P 0 = ContinuousLinearMap.id ℝ E)
    (hπ : (∫ t in 0..T, ‖A t‖) < Real.pi)
    (x : E) (hx : x ≠ 0) (r : ℝ) (hNeg : r ≤ 0) :
    P T x ≠ r • x := by
  sorry

end Coelestis.QuantumDynamics
