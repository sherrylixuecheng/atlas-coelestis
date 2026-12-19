import Coelestis.CriticalPhenomena.PlanarXYLimit

/-!
# CP-22 · Positive semidefinite finite-volume XY correlations

The spin product at fixed angles is a Gram kernel of two-component
unit vectors. Integrating its quadratic form under the positive
Gibbs weight proves positivity for every finite set of sites.
This supplies the ordinary correlation positivity of the kernel.
The stronger duplicate-spin inequality and monotonicity under
adding bonds require separate arguments.
-/

set_option autoImplicit false
open MeasureTheory Matrix
open scoped BigOperators Matrix

namespace Coelestis.CriticalPhenomena

theorem planarXY_correlation_gram {ι : Type*} [Fintype ι]
    (n : ℕ) (β : ℝ) (site : ι → ℤ × ℤ) :
    (Matrix.of fun i j => planarXYCorrelation n β (site i) (site j)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simpa [Matrix.conjTranspose_apply] using planarXYCorrelation_symm n β (site j) (site i)
  intro a
  rw [star_trivial]
  let θi (θ : ↥(planarXYBox n) → ℝ) (i : ι) := 2 * Real.pi * planarXYAngle n θ (site i)
  let F (i j : ι) (θ : ↥(planarXYBox n) → ℝ) :=
    (a i * a j * planarXYDot n θ (site i) (site j)) * planarXYWeight n β θ
  have hInt (i j : ι) : Integrable (F i j) (planarXYReference n) := by
    have hθ (x : ℤ × ℤ) : Measurable (fun θ => planarXYAngle n θ x) := by
      unfold planarXYAngle
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    apply (planarXYWeight_integrable n β).bdd_mul
      (c := |a i * a j|) (measurable_const.mul
        (Real.continuous_cos.measurable.comp (measurable_const.mul
          ((hθ (site i)).sub (hθ (site j)))))).aestronglyMeasurable
    exact ae_of_all _ fun θ => by
      change ‖(a i * a j) * Real.cos (2 * Real.pi *
        (planarXYAngle n θ (site i) - planarXYAngle n θ (site j)))‖ ≤ |a i * a j|
      rw [Real.norm_eq_abs, abs_mul (a i * a j)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  let Z := ∫ θ, planarXYWeight n β θ ∂planarXYReference n
  have hZ : 0 < Z := planarXYPartition_pos n β
  have hq :
      (∑ i, ∑ j, a i * (planarXYCorrelation n β (site i) (site j) * a j)) =
        (∫ θ, ∑ i, ∑ j, F i j θ ∂planarXYReference n) / Z := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hInt i j), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [F]
    simp_rw [mul_assoc (a i * a j)]
    rw [integral_const_mul, planarXYCorrelation]
    change a i * (_ / Z * a j) = _
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [hq]
  apply div_nonneg _ hZ.le
  apply integral_nonneg
  intro θ
  have hpoint : (∑ i, ∑ j, F i j θ) = planarXYWeight n β θ *
      ((∑ i, a i * Real.cos (θi θ i)) ^ 2 + (∑ i, a i * Real.sin (θi θ i)) ^ 2) := by
    rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hc : planarXYDot n θ (site i) (site j) = Real.cos (θi θ i - θi θ j) := by
      simp [planarXYDot, θi, mul_sub]
    dsimp only [F]
    rw [hc, Real.cos_sub]
    ring
  change 0 ≤ ∑ i, ∑ j, F i j θ
  rw [hpoint]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Coelestis.CriticalPhenomena
