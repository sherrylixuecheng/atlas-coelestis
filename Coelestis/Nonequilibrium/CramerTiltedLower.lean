import Mathlib

/-!
# NE-18 · Finite-sample tilted lower bound

An exponential change of measure with a known tilted second moment gives
a lower bound for the original mass of a neighborhood of the tilt center.
The proof applies the second-moment inequality to the complement and bounds
the inverse likelihood ratio on the neighborhood. For centered sample means
under a product tilt the moment is of order 1/n. The existence and moment
formulas of the continuum product tilt, optimization over centers, and the
full closed-set upper bound are separate steps.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

/-- A finite tilted Chebyshev bound transferred back to the original weights.
Here `rate` is the negative log likelihood at the center and `t` is the
coefficient of the centered observable in the log likelihood. -/
theorem cramer_tilted_neighborhood_lower {ι : Type*} [Fintype ι]
    (p q x : ι → ℝ) (a δ t rate : ℝ) (hδ : 0 < δ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∑ i, q i = 1)
    (htilt : ∀ i, q i = p i * Real.exp (rate + t * (x i - a))) :
    Real.exp (-rate - |t| * δ) *
        (1 - (∑ i, q i * (x i - a) ^ 2) / δ ^ 2) ≤
      ∑ i : ι, if |x i - a| < δ then p i else 0 := by
  classical
  have hq₀ (i : ι) : 0 ≤ q i := by
    rw [htilt]
    exact mul_nonneg (hp i) (Real.exp_pos _).le
  have hsecond : δ ^ 2 * (∑ i : ι, if |x i - a| < δ then 0 else q i) ≤
      ∑ i, q i * (x i - a) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : |x i - a| < δ
    · simp [hi, mul_nonneg (hq₀ i) (sq_nonneg _)]
    · rw [if_neg hi, mul_comm (δ ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (hq₀ i)
      rw [← sq_abs (x i - a)]
      nlinarith [mul_nonneg (sub_nonneg.2 (le_of_not_gt hi))
        (add_nonneg (abs_nonneg (x i - a)) hδ.le)]
  have hsplit : (∑ i : ι, if |x i - a| < δ then 0 else q i) +
      (∑ i : ι, if |x i - a| < δ then q i else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hq]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : |x i - a| < δ <;> simp [hi]
  have hgood : 1 - (∑ i, q i * (x i - a) ^ 2) / δ ^ 2 ≤
      ∑ i : ι, if |x i - a| < δ then q i else 0 := by
    have hbad : (∑ i : ι, if |x i - a| < δ then 0 else q i) ≤
        (∑ i, q i * (x i - a) ^ 2) / δ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
      simpa only [mul_comm] using hsecond
    linarith
  refine (mul_le_mul_of_nonneg_left hgood (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : |x i - a| < δ
  · rw [if_pos hi, if_pos hi, htilt, mul_left_comm, ← Real.exp_add]
    have hlin : t * (x i - a) ≤ |t| * δ := calc
      t * (x i - a) ≤ |t * (x i - a)| := le_abs_self _
      _ = |t| * |x i - a| := abs_mul _ _
      _ ≤ |t| * δ := mul_le_mul_of_nonneg_left hi.le (abs_nonneg _)
    have he := Real.exp_le_exp.2
      (show -rate - |t| * δ + (rate + t * (x i - a)) ≤ 0 by linarith)
    rw [Real.exp_zero] at he
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hp i)
  · simp [hi]

end Coelestis.Nonequilibrium
