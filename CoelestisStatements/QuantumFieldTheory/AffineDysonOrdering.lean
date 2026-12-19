import Mathlib

/-!
# QF-04 · Second-order time ordering for an affine interaction

For a bounded interaction H(t) = A + t B in a complete real normed algebra,
the second Dyson coefficient over [0,1] has different weights for AB and BA.
The ordered coefficient differs from half the square of the integrated
interaction by (BA − AB)/12. This finite-time calculation does not construct
a relativistic scattering operator or renormalized Feynman rules.
-/
namespace Coelestis.QuantumFieldTheory

open scoped Interval
open intervalIntegral

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- The time integral of an affine interaction from zero. -/
theorem affine_interaction_integral (A B : E) (t : ℝ) :
    (∫ s in 0..t, A + s • B) = t • A + (t^2 / 2) • B := by
  sorry

/-- The second ordered coefficient for an affine interaction on the unit interval. -/
theorem affine_dyson_second (A B : E) :
    (∫ s in (0 : ℝ)..1, (A + s • B) * (∫ u in (0 : ℝ)..s, A + u • B)) =
      (1 / 2 : ℝ) • (A*A) + (1 / 6 : ℝ) • (A*B) +
      (1 / 3 : ℝ) • (B*A) + (1 / 8 : ℝ) • (B*B) := by
  sorry

/-- The discrepancy from the unordered second coefficient is a commutator term. -/
theorem affine_dyson_commutator (A B : E) :
    (∫ s in (0 : ℝ)..1, (A + s • B) * (∫ u in (0 : ℝ)..s, A + u • B)) =
      (1 / 2 : ℝ) • ((A + (1 / 2 : ℝ) • B) * (A + (1 / 2 : ℝ) • B)) +
      (1 / 12 : ℝ) • (B*A - A*B) := by
  sorry

end Coelestis.QuantumFieldTheory
