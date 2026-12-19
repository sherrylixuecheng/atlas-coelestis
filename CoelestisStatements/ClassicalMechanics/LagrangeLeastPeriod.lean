import LagrangeThreeBody.Nondegeneracy
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Fundamental period of the labelled Lagrange orbit (CM-44)

A recurrence of the labelled equilateral configuration fixes a nonzero position
in its centre-of-mass frame. Its rotation factor is therefore one, so a positive
recurrence time must contain at least one complete rotation. The imported period
is attained and is the least positive recurrence time.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open LagrangeThreeBody

/-- The imported orbital period is the least positive period of the labelled configuration. -/
theorem lagrange_labelled_period_isLeast (p : Parameters) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (trajectory p) T} (orbitPeriod p) := by
  sorry

end Coelestis.ClassicalMechanics
