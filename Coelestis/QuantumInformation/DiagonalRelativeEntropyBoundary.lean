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
  rcases hSupport with ⟨hy,hy'⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · let V := (1 - t) * y + t * y'
    have hV : 0 < V := by
      by_cases hz : t = 0
      · simpa [V, hz] using hy
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hy.le)
          (mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) hy')
    let a := (1 - t) * y / V
    let b := t * y' / V
    have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr ht') hy.le) hV.le
    have hb : 0 ≤ b := div_nonneg (mul_nonneg ht hy'.le) hV.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div]
      exact div_self hV.ne'
    have hmix : ((1 - t) * x + t * x') / V =
        a * (x / y) + b * (x' / y') := by
      dsimp [a, b]
      field_simp [hV.ne', hy.ne', hy'.ne']
      <;> ring
    have hJ := Real.convexOn_mul_log.2 (show x / y ∈ Set.Ici 0 by exact div_nonneg hx hy.le)
      (show x' / y' ∈ Set.Ici 0 by exact div_nonneg hx' hy'.le) ha hb hab
    have hScaled := mul_le_mul_of_nonneg_left hJ hV.le
    simp only [smul_eq_mul] at hScaled
    rw [← hmix] at hScaled
    have hRight : V * (a * (x / y * Real.log (x / y)) +
        b * (x' / y' * Real.log (x' / y'))) =
        (1 - t) * diagonalRelativeTerm x y + t * diagonalRelativeTerm x' y' := by
      dsimp [diagonalRelativeTerm, a, b]
      field_simp [hV.ne', hy.ne', hy'.ne']
      <;> ring
    rw [hRight] at hScaled
    exact hScaled
  · simp [diagonalRelativeTerm]

/-- Summing the scalar perspectives gives diagonal joint convexity on a common support. -/
theorem diagonal_relative_entropy_joint_convex {ι : Type*} [Fintype ι]
    (x y x' y' : ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : ∀ i, (0 < y i ∧ 0 < y' i) ∨
      (y i = 0 ∧ y' i = 0 ∧ x i = 0 ∧ x' i = 0)) :
    (∑ i, diagonalRelativeTerm ((1 - t) * x i + t * x' i) ((1 - t) * y i + t * y' i)) ≤
      (1 - t) * (∑ i, diagonalRelativeTerm (x i) (y i)) +
        t * (∑ i, diagonalRelativeTerm (x' i) (y' i)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    diagonal_relative_term_joint_convex (hx i) (hx' i) ht ht' (hSupport i)

end Coelestis.QuantumInformation
