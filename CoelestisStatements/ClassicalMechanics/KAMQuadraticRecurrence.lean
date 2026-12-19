import Mathlib

/-!
# CM-14 · Quadratic recurrence with growing small-divisor losses

For a Newton scheme on strips with geometrically decreasing width losses,
suppose each step costs at most C B^n in the quadratic residual estimate.
Rescaling by C B^(n+1) reduces the majorant to repeated squaring. A
separate correction estimate of the same growth gives absolutely
summable changes. This supplies cumulative numerical control once the
nonlinear analytic step estimates have been obtained.
-/

set_option autoImplicit false
namespace Coelestis.ClassicalMechanics

/-- Rescale the residual so that the iteration is bounded by repeated squaring. -/
theorem kam_quadratic_majorant (e : ℕ → ℝ) (C B q : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : 0 ≤ q) (he : ∀ n, 0 ≤ e n)
    (hInitial : C * B * e 0 ≤ q)
    (hStep : ∀ n, e (n + 1) ≤ C * B ^ n * (e n) ^ 2) (n : ℕ) :
    C * B ^ (n + 1) * e n ≤ q ^ (2 ^ n : ℕ) := by
  sorry

/-- A correction with the same geometric loss is absolutely summable. -/
theorem kam_summable_newton_corrections (e d : ℕ → ℝ) (C B q D : ℝ)
    (hC : 0 < C) (hB : 0 < B) (hq : 0 ≤ q) (hqSmall : q < 1) (hD : 0 ≤ D)
    (he : ∀ n, 0 ≤ e n) (hInitial : C * B * e 0 ≤ q)
    (hStep : ∀ n, e (n + 1) ≤ C * B ^ n * (e n) ^ 2)
    (hCorrection : ∀ n, |d n| ≤ D * B ^ n * e n) : Summable (fun n => |d n|) := by
  sorry

end Coelestis.ClassicalMechanics
