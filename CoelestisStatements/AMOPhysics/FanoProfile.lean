import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# AM-41 · Reduced Fano line profile

The input is Fano's normalized rational profile (1961, Eq. 21), with real asymmetry
parameter `q` and real reduced detuning `ε`. The intensity is nonnegative and vanishes
exactly when the numerator vanishes. Its global upper bound follows by writing the
difference, over the common denominator, as the square `(q * ε - 1)^2`.

Deriving the reduced profile from the continuum Hamiltonian belongs to AM-29.
-/

namespace Coelestis.AMOPhysics

/-- The dimensionless Fano profile at reduced detuning `ε`. -/
noncomputable def fanoProfile (q ε : ℝ) : ℝ :=
  (q + ε) ^ 2 / (1 + ε ^ 2)

/-- The profile is nonnegative and its only zero is the cancellation point `ε = -q`. -/
theorem fano_profile_min (q ε : ℝ) :
    0 ≤ fanoProfile q ε ∧ (fanoProfile q ε = 0 ↔ ε = -q) := by
  sorry

/-- The upper bound is attained exactly at `q * ε = 1`, hence at `1 / q` for
`q ≠ 0`, and is unattained when `q = 0`. -/
theorem fano_profile_max (q ε : ℝ) :
    fanoProfile q ε ≤ 1 + q ^ 2 ∧
      (fanoProfile q ε = 1 + q ^ 2 ↔ q * ε = 1) := by
  sorry

end Coelestis.AMOPhysics
