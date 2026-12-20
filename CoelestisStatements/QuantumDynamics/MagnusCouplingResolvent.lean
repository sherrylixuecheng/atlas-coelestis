import CoelestisStatements.QuantumDynamics.MagnusNegativeRay
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# QD-11 · Complex coupling and the resolvent segment

For finite-dimensional complex Hilbert-space evolution, the existing
real-sphere path-length argument applies to the underlying real
Hilbert space, with the same operator norm. This excludes every
nonpositive real number from the spectrum at complex coupling `z`
when the integrated norm multiplied by `‖z‖` is less than π.
A scalar rescaling then establishes invertibility along the full
affine segment from the identity to the endpoint propagator. The
propagator is supplied as a solution of the initial-value problem.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.QuantumDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex coupling preserves the negative-ray exclusion up to the
factor `‖z‖` in the integrated operator norm. -/
theorem magnus_coupling_spectrum_avoids_nonpositive
    [FiniteDimensional ℂ E] (A P : ℝ → E →L[ℂ] E)
    (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi)
    (r : ℝ) (hr : r ≤ 0) :
    (r : ℂ) ∉ spectrum ℂ (P T) := by
  sorry

/-- An operator with spectrum off the nonpositive real axis has an
invertible identity-to-operator segment, including its two endpoints. -/
theorem magnus_resolvent_segment_isUnit (U : E →L[ℂ] E)
    (hSpectrum : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ U)
    (s : ℝ) (hs : s ∈ Icc 0 1) :
    IsUnit (1 + (s : ℂ) • (U - 1)) := by
  sorry

end Coelestis.QuantumDynamics
