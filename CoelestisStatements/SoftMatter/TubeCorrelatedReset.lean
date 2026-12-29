import CoelestisStatements.SoftMatter.TubeRenewalFiniteMean

/-!
# PS-92 · Nearest-neighbor covariance correction for tube reset diffusion

Given centered scalar square-integrable steps, assume one common variance,
one common adjacent covariance, and zero covariance at longer lags. The
deterministic-count net displacement has variance equal to the step count
times the variance plus twice the number of adjacent pairs times their
covariance. For the independent renewal clock, average this expression
over the completed count on a separate probability space. The adjacent-pair
count differs from the completed count by at most one. Its bounded correction
vanishes after division by elapsed time, and the finite-mean renewal theorem
gives the asymptotic coordinate diffusivity without a minimum holding time.

The covariance law and clock hypotheses are inputs. The result concerns
a scalar reset coordinate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace Coelestis.SoftMatter

/-- The centered steps have a deterministic-count second moment with one contribution
from each adjacent pair and no contribution from longer lags. -/
theorem tube_correlated_step_sum_sq {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (X : ℕ → Ξ → ℝ) (v c : ℝ)
    (hX : ∀ i, MemLp (X i) 2 ν)
    (hMean : ∀ i, (∫ ξ, X i ξ ∂ν) = 0)
    (hVar : ∀ i, (∫ ξ, (X i ξ) ^ 2 ∂ν) = v)
    (hAdjacent : ∀ i, (∫ ξ, X i ξ * X (i + 1) ξ ∂ν) = c)
    (hOffBand : ∀ i j, i + 1 < j → (∫ ξ, X i ξ * X j ξ ∂ν) = 0) (n : ℕ) :
    (∫ ξ, (∑ i ∈ Finset.range n, X i ξ) ∂ν) = 0 ∧
      (∫ ξ, (∑ i ∈ Finset.range n, X i ξ) ^ 2 ∂ν) = (n : ℝ) * v + 2 * ((n - 1 : ℕ) : ℝ) * c := by
  sorry

/-- For a separate finite-mean renewal clock, adjacent step covariance changes
the long-time coordinate diffusivity by the covariance divided by the mean wait. -/
theorem tube_correlated_net_diffusivity_finite_mean
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ) (X : ℕ → Ξ → ℝ) (v c : ℝ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hP : ∀ t, Measurable (P t))
    (hClock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
      tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω)
    (hX : ∀ i, MemLp (X i) 2 ν)
    (hMean : ∀ i, (∫ ξ, X i ξ ∂ν) = 0)
    (hVar : ∀ i, (∫ ξ, (X i ξ) ^ 2 ∂ν) = v)
    (hAdjacent : ∀ i, (∫ ξ, X i ξ * X (i + 1) ξ ∂ν) = c)
    (hOffBand : ∀ i j, i + 1 < j → (∫ ξ, X i ξ * X j ξ ∂ν) = 0) :
    Tendsto (fun t : ℝ => tubeNetMSD μ ν P X t / (2 * t)) atTop
      (𝓝 ((v + 2 * c) / (2 * ∫ ω, D 0 ω ∂μ))) := by
  sorry

end Coelestis.SoftMatter
