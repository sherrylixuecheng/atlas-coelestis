import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of the flat massless spin-two normalization

For the standard five-term, local, two-derivative operator on a symmetric
rank-two field, the linearized divergence identity gives three coefficient
relations.  Formal self-adjointness gives the fourth.  This file proves the
resulting algebraic fact: every coefficient is fixed by the coefficient of
the wave term.

The tensor-calculus derivation of the four hypotheses is not encoded here.
The result isolates the finite-dimensional coefficient theorem used by that
standard derivation.
-/

namespace GravityScreening

/-- The four Ward/self-adjointness relations for the standard five-term
massless spin-two operator leave only its overall scale.  With the convention
that symmetrization includes a factor `1/2`, the coefficient pattern is
`(a,-2a,a,a,-a)`. -/
theorem pauliFierz_coefficients_unique
    (a b c d e : ℝ)
    (hdivergenceWave : a + b / 2 = 0)
    (hdivergenceDouble : b / 2 + d = 0)
    (hdivergenceTrace : c + e = 0)
    (hselfAdjoint : c = d) :
    b = -2 * a ∧ c = a ∧ d = a ∧ e = -a := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end GravityScreening
