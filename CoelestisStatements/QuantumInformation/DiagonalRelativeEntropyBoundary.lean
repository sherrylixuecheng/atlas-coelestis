import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# QI-111 · Joint convexity on a common support in the diagonal sector

Represent commuting diagonal states by nonnegative coordinate lists. Use the
closed perspective y (x/y) log(x/y), with the common zero-support value zero.
On shared support the two denominators are positive. Dividing by the
mixed denominator reduces joint convexity to the scalar convexity of x log x,
and summation gives the diagonal entropy inequality for rank-deficient states.
-/

namespace Coelestis.QuantumInformation

/-- Real-valued relative-entropy coordinate on (x ≥ 0, y > 0) or (x = y = 0).
Outside this domain the real-valued expression does not represent relative entropy. -/
noncomputable def diagonalRelativeTerm (x y : ℝ) : ℝ :=
  y * ((x / y) * Real.log (x / y))

/-- Convexity of one coordinate of the diagonal relative entropy. -/
theorem diagonal_relative_term_joint_convex {x y x' y' t : ℝ}
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : (0 < y ∧ 0 < y') ∨ (y = 0 ∧ y' = 0 ∧ x = 0 ∧ x' = 0)) :
    diagonalRelativeTerm ((1 - t) * x + t * x') ((1 - t) * y + t * y') ≤
      (1 - t) * diagonalRelativeTerm x y + t * diagonalRelativeTerm x' y' := by
  sorry

/-- Summing the scalar perspectives gives diagonal joint convexity on a common support. -/
theorem diagonal_relative_entropy_joint_convex {ι : Type*} [Fintype ι]
    (x y x' y' : ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : ∀ i, (0 < y i ∧ 0 < y' i) ∨
      (y i = 0 ∧ y' i = 0 ∧ x i = 0 ∧ x' i = 0)) :
    (∑ i, diagonalRelativeTerm ((1 - t) * x i + t * x' i) ((1 - t) * y i + t * y' i)) ≤
      (1 - t) * (∑ i, diagonalRelativeTerm (x i) (y i)) +
        t * (∑ i, diagonalRelativeTerm (x' i) (y' i)) := by
  sorry

end Coelestis.QuantumInformation
