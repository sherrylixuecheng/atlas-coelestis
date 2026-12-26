import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Coelestis.Analytical.Calibration

/-!
# AN-08 · Measure-theoretic variance of the calibration slope

**Theory.** Responses `a + b xᵢ + eᵢ` with square-integrable errors. AN-08.7 evaluates the
propagation formula for the slope; here the variance is Mathlib's `Var`.

**Results.** For pairwise uncorrelated errors of common variance `v` the least-squares slope has
variance `v / S_xx` (`variance_lsSlope`); neither independence nor zero mean is needed.
Uncorrelatedness cannot be dropped: if all readings share one error `Z`, the slope has variance
zero (`variance_lsSlope_common_error`), whatever `Var Z` is.

**Proof sketch.** The slope is `b + Σ wᵢ eᵢ`; use the covariance quadratic form of AN-08.26 and
`Σ wᵢ² = 1/S_xx`. A common error is absorbed into the intercept.

**Not covered.** Estimated variances, Student intervals, the inverse prediction.
Catalogue id: AN-08 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Analytical

open MeasureTheory ProbabilityTheory

/-- Variance of the least-squares slope for uncorrelated errors of equal variance. -/
theorem variance_lsSlope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b v : ℝ)
    {e : ι → Ω → ℝ} (hL2 : ∀ i, MemLp (e i) 2 P)
    (hCov : ∀ i j, cov[e i, e j; P] = if i = j then v else 0) :
    Var[fun ω => lsSlope x (fun i => a + b * x i + e i ω); P] = v / calSxx x := by
  have hForm : (fun ω => lsSlope x (fun i => a + b * x i + e i ω)) =
      fun ω => b + ∑ i, slopeWeight x i * e i ω := by
    funext ω
    rw [lsSlope_add hx (fun i => a + b * x i) (fun i => e i ω), lsSlope_exact hx,
      lsSlope_eq_sum_slopeWeight hx]
  have hS : calSxx x ≠ 0 := (calSxx_pos hx).ne'
  have hWeights : ∑ i, slopeWeight x i * slopeWeight x i = 1 / calSxx x := by
    have h : ∑ i, slopeWeight x i * slopeWeight x i =
        (∑ i, (x i - calMean x) ^ 2) / calSxx x ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold slopeWeight
      ring
    have hDef : ∑ i, (x i - calMean x) ^ 2 = calSxx x := rfl
    rw [h, hDef]
    field_simp
  rw [hForm, variance_affine_response hL2]
  have hInner : ∀ i, ∑ j, slopeWeight x i * slopeWeight x j * cov[e i, e j; P] =
      slopeWeight x i * slopeWeight x i * v := by
    intro i
    simp only [hCov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hInner]
  rw [← Finset.sum_mul, hWeights]
  ring

/-- An error common to all readings does not affect the slope. -/
theorem variance_lsSlope_common_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (a b : ℝ) (Z : Ω → ℝ) :
    Var[fun ω => lsSlope x (fun i => a + b * x i + Z ω); P] = 0 := by
  have hForm : (fun ω => lsSlope x (fun i => a + b * x i + Z ω)) = fun _ => b := by
    funext ω
    have h : (fun i => a + b * x i + Z ω) = fun i => (a + Z ω) + b * x i := by
      funext i
      ring
    rw [h, lsSlope_exact hx]
  rw [hForm]
  simp [variance_eq_integral aemeasurable_const]

end Coelestis.Analytical
