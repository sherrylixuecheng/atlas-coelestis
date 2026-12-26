import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import CoelestisStatements.Analytical.Calibration

/-!
# AN-04 · Which integrability does small-noise propagation of uncertainty need?

**Theory.** First-order propagation reads
`Var f(m + ε (X - m)) / ε² → Σᵢ Σⱼ ∂ᵢf ∂ⱼf cov(Xᵢ, Xⱼ)`. AN-08.27 proves it for bounded inputs.

**Results.**
* `tendsto_variance_smallNoise_of_linear_growth`: bounded inputs can be replaced by
  square-integrable ones if `|f x - f m| ≤ K ‖x - m‖` for all `x` (`f` differentiable at `m`).
* `quarticResponse_variance_zero`, `quarticResponse_no_propagation`: for a standard Gaussian
  input and `f x = x + exp (x⁴)`, `f (ε X)` is not square integrable for any `ε ≠ 0`. Mathlib's
  real-valued variance is then `0`, and the limit `Var X = 1` fails, although `f` is smooth and
  `f' 0 = 1`.

**Proof sketch.** Dominated convergence for the difference quotients with the dominating function
`K Σ |Xᵢ - mᵢ|`. For the counterexample, beyond `1/ε² + 1/|ε|` the Gaussian density times the
square of the response is at least `(√(2π))⁻¹/4`, which is not integrable on a half-line.

**Not covered.** Growth of higher order with matching moments (proved in the accompanying note).
Catalogue id: AN-04 (counterexample), extends AN-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Analytical

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- Smooth response with derivative one at zero and faster than Gaussian growth. -/
noncomputable def quarticResponse (x : ℝ) : ℝ := x + Real.exp (x ^ 4)

/-- Small-noise propagation for square-integrable inputs and a response of at most linear
growth about the expansion point. -/
theorem tendsto_variance_smallNoise_of_linear_growth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {m : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (hX : ∀ i, MemLp (X i) 2 P)
    {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ} (hMeas : Measurable f)
    (hf : HasFDerivAt f f' m) (hGrowth : ∀ x, |f x - f m| ≤ K * ‖x - m‖) :
    Tendsto (fun ε : ℝ => Var[fun ω => f (fun i => m i + ε * (X i ω - m i)); P] / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (∑ i, ∑ j, f' (Pi.single i 1) * f' (Pi.single j 1) * cov[X i, X j; P])) := by
  sorry

/-- The quartic-exponential response of a scaled standard Gaussian is not square integrable. -/
theorem quarticResponse_not_memLp {ε : ℝ} (hε : ε ≠ 0) :
    ¬ MemLp (fun x : ℝ => quarticResponse (ε * x)) 2 (gaussianReal 0 1) := by
  sorry

/-- Mathlib's variance of the response is zero for every nonzero noise level. -/
theorem quarticResponse_variance_zero {ε : ℝ} (hε : ε ≠ 0) :
    Var[fun x : ℝ => quarticResponse (ε * x); gaussianReal 0 1] = 0 := by
  sorry

/-- The first-order propagation limit fails for this smooth response of a Gaussian input. -/
theorem quarticResponse_no_propagation :
    HasDerivAt quarticResponse 1 0 ∧ Var[fun x : ℝ => x; gaussianReal 0 1] = 1 ∧
      ¬ Tendsto (fun ε : ℝ =>
          Var[fun x : ℝ => quarticResponse (ε * x); gaussianReal 0 1] / ε ^ 2) (𝓝[≠] 0)
        (𝓝 (1 ^ 2 * Var[fun x : ℝ => x; gaussianReal 0 1])) := by
  sorry

end Coelestis.Analytical
