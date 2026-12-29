import CoelestisStatements.SoftMatter.TubeNetDiffusivity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.HittingTime

/-!
# PS-86 · Mean renewal rate without a waiting-time floor

For independent identically distributed nonnegative waits with positive finite
mean, the expected completed count grows at the reciprocal mean rate. At each
fixed time, the accumulated clock determines whether the next wait is sampled.
Bounded Wald summation with capped waits controls the expected first overshoot
index. Uncapped waits give the opposite inequality, and the capped means tend
to the original mean. The resulting count limit also controls the net coordinate
mean-square displacement for an independent centered step process. Written by
GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Topology ProbabilityTheory

namespace Coelestis.SoftMatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Elapsed time after `n` completed renewals. -/
def tubeRenewalEpoch (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, D i ω

omit [IsProbabilityMeasure μ] in
/-- The first strict crossing defines a measurable completed count. Almost surely the
renewal epochs diverge, so this count brackets every nonnegative time, including ties. -/
theorem exists_tube_renewal_count_finite_mean (D : ℕ → Ω → ℝ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hNonneg : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ D i ω) :
    ∃ P : ℝ → Ω → ℕ, (∀ t, Measurable (P t)) ∧
      (∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
        tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω) := by
  sorry

/-- The expected completed count is finite at every nonnegative time and grows at reciprocal
mean rate. The supplied count is characterized by the last completed and first later epoch. -/
theorem tube_mean_renewal_count_finite_mean (D : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hP : ∀ t, Measurable (P t))
    (hClock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
      tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => (P t ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => (∫ ω, (P t ω : ℝ) ∂μ) / t) atTop
        (𝓝 (1 / (∫ ω, D 0 ω ∂μ))) := by
  sorry

/-- For independent centered steps on a separate probability space, the coordinate net
mean-square displacement has the renewal diffusivity without a positive lower bound on waits. -/
theorem tube_net_diffusivity_finite_mean {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (D : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ) (X : ℕ → Ξ → ℝ) (v : ℝ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hP : ∀ t, Measurable (P t))
    (hClock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
      tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω)
    (hX : ∀ i, MemLp (X i) 2 ν) (hXi : Pairwise ((· ⟂ᵢ[ν] ·) on X))
    (hMean : ∀ i, (∫ ξ, X i ξ ∂ν) = 0) (hVar : ∀ i, (∫ ξ, (X i ξ) ^ 2 ∂ν) = v) :
    Tendsto (fun t : ℝ => tubeNetMSD μ ν P X t / (2 * t)) atTop
      (𝓝 (v / (2 * ∫ ω, D 0 ω ∂μ))) := by
  sorry

end Coelestis.SoftMatter
