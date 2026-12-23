import Mathlib

/-!
# QD-11 · Absolute convergence of the ordered Dyson coefficients

For continuous generators in a real normed algebra, recursively integrate
the products A(s)Dₙ(s). A constant norm bound M on [0,T] gives
‖Dₙ(t)‖ ≤ (Mt)ⁿ/n!, by induction on the number of time orderings.
The Dyson series therefore converges absolutely in a Banach algebra.
The Magnus logarithm and its sharp π convergence bound are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Nat

namespace Coelestis.QuantumDynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The time-ordered integrals, recursively over the latest of n ordered times. -/
noncomputable def dysonOrderedTerm (A : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in 0..t, A s * dysonOrderedTerm A n s

/-- All ordered coefficient paths are continuous for a continuous generator. -/
theorem continuous_dysonOrderedTerm (A : ℝ → B) (hA : Continuous A) (n : ℕ) :
    Continuous (dysonOrderedTerm A n) := by
  sorry

/-- Factorial majorant under a uniform generator norm bound on the observation interval. -/
theorem dysonOrderedTerm_norm_le [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖dysonOrderedTerm A n t‖ ≤ (M * t)^n / (n ! : ℝ) := by
  sorry

/-- Absolute convergence of the time-ordered series on bounded positive intervals. -/
theorem summable_norm_dysonOrderedTerm [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Summable (fun n => ‖dysonOrderedTerm A n t‖) := by
  sorry

/-- The summed ordered series is bounded by the corresponding exponential majorant. -/
theorem norm_tsum_dysonOrderedTerm_le_exp [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖∑' n, dysonOrderedTerm A n t‖ ≤ Real.exp (M * t) := by
  sorry

end Coelestis.QuantumDynamics
