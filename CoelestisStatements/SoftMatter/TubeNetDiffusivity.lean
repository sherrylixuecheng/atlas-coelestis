import CoelestisStatements.SoftMatter.ReptationRenewalRate
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# PS-11 · Net mean-square displacement of an independent tube renewal walk

The clock and the centered scalar coil steps are drawn on separate
probability spaces. Pairwise independence of the steps cancels the cross
terms of the net displacement at each fixed renewal count. The second
moment is averaged over the clock by an iterated integral. A positive
minimum waiting time bounds the completed count uniformly after division by
elapsed time, allowing the renewal-clock strong law to pass to the mean.
For an isotropic coil, its variance per coordinate is one third of the
ideal-chain second moment.
-/

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Function

namespace Coelestis.SoftMatter

/-- Mean-square net displacement along one coordinate at time `t`. -/
noncomputable def tubeNetMSD {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (P : ℝ → Ω → ℕ) (X : ℕ → Ξ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (∫ ξ, (∑ i ∈ Finset.range (P t ω), X i ξ) ^ 2 ∂ν) ∂μ

/-- The mean-square displacement at a deterministic renewal count. -/
theorem tube_step_sum_sq {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (X : ℕ → Ξ → ℝ) (v : ℝ)
    (hX : ∀ i, MemLp (X i) 2 ν)
    (hXi : Pairwise ((· ⟂ᵢ[ν] ·) on X))
    (hMean : ∀ i, (∫ ξ, X i ξ ∂ν) = 0)
    (hVar : ∀ i, (∫ ξ, (X i ξ) ^ 2 ∂ν) = v) (n : ℕ) :
    (∫ ξ, (∑ i ∈ Finset.range n, X i ξ) ^ 2 ∂ν) = (n : ℝ) * v := by
  sorry

/-- The coordinate MSD divided by twice elapsed time converges to the
coordinate variance divided by twice the mean renewal time. -/
theorem tube_net_diffusivity {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ) (X : ℕ → Ξ → ℝ) (v δ : ℝ)
    (hδ : 0 < δ) (hv : 0 ≤ v)
    (hD : Integrable (D 0) μ)
    (hDi : Pairwise ((· ⟂ᵢ[μ] ·) on D))
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hpos : 0 < ∫ ω, D 0 ω ∂μ)
    (hP : ∀ t, Measurable (P t))
    (hclock : ∀ᵐ ω ∂μ, (∀ i, δ ≤ D i ω) ∧
      ∀ t : ℝ, 0 < t → (∑ i ∈ Finset.range (P t ω), D i ω) ≤ t ∧
        t < ∑ i ∈ Finset.range (P t ω + 1), D i ω)
    (hX : ∀ i, MemLp (X i) 2 ν)
    (hXi : Pairwise ((· ⟂ᵢ[ν] ·) on X))
    (hMean : ∀ i, (∫ ξ, X i ξ ∂ν) = 0)
    (hVar : ∀ i, (∫ ξ, (X i ξ) ^ 2 ∂ν) = v) :
    Tendsto (fun t : ℝ => tubeNetMSD μ ν P X t / (2 * t)) atTop
      (𝓝 (v / (2 * ∫ ω, D 0 ω ∂μ))) := by
  sorry

/-- The renewal diffusivity gives the inverse-square law when the mean wait
is the fixed-tube midpoint exit time and the coordinate variance is the
isotropic ideal-coil value. -/
theorem tube_net_fixed_model_ratio (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ)
    (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ) (u : ℕ → ℝ)
    (hExit : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u) :
    ((N : ℝ) * b ^ 2 / 3) / (2 * u N) =
      (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2 := by
  sorry

end Coelestis.SoftMatter
