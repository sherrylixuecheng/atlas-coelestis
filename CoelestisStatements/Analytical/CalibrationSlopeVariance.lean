import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import CoelestisStatements.Analytical.Calibration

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
  sorry

/-- An error common to all readings does not affect the slope. -/
theorem variance_lsSlope_common_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (a b : ℝ) (Z : Ω → ℝ) :
    Var[fun ω => lsSlope x (fun i => a + b * x i + Z ω); P] = 0 := by
  sorry

end Coelestis.Analytical
