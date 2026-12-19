import CoelestisStatements.SoftMatter.ReptationExitTime
import Mathlib.Probability.StrongLaw

/-!
# PS-11 · Long-time renewal rate in a fixed tube

Independent identically distributed renewal times and squared coil-step
lengths obey separate strong laws. Invert the renewal clock by squeezing
between successive renewal epochs. The time-normalized squared-step
reward then tends to the coil variance divided by the mean exit time.
The midpoint exit equation and ideal-chain variance give an inverse
square in chain length after division by six. The means are matched to
those microscopic models. The observable is the completed squared-step
reward under independent renewals.
-/

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory RealInnerProductSpace Function

namespace Coelestis.SoftMatter

/-- Long-time completed renewal reward, with the completed count characterized
by the two adjacent renewal epochs. -/
theorem tube_renewal_reward_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D Y : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ)
    (hD : Integrable (D 0) μ) (hY : Integrable (Y 0) μ)
    (hDi : Pairwise ((· ⟂ᵢ[μ] ·) on D)) (hYi : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hpos : 0 < ∫ ω, D 0 ω ∂μ)
    (hclock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧
      ∀ᶠ t : ℝ in atTop, (∑ i ∈ Finset.range (P t ω), D i ω) ≤ t ∧
        t < ∑ i ∈ Finset.range (P t ω + 1), D i ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => (∑ i ∈ Finset.range (P t ω), Y i ω) / (6 * t))
      atTop (𝓝 ((∫ ω, Y 0 ω ∂μ) / (6 * ∫ ω, D 0 ω ∂μ))) := by
  sorry

/-- Match the renewal means to the fixed-tube midpoint exit and the ideal coil. -/
theorem reptation_long_time_inverse_square {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (u : ℕ → ℝ) (hExit : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u)
    (r : Fin N → Ω → E) (hInt : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hCorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0)
    (D Y : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ)
    (hD : Integrable (D 0) μ) (hY : Integrable (Y 0) μ)
    (hDi : Pairwise ((· ⟂ᵢ[μ] ·) on D)) (hYi : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hMeanD : (∫ ω, D 0 ω ∂μ) = u N)
    (hMeanY : (∫ ω, Y 0 ω ∂μ) = ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ)
    (hclock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧
      ∀ᶠ t : ℝ in atTop, (∑ i ∈ Finset.range (P t ω), D i ω) ≤ t ∧
        t < ∑ i ∈ Finset.range (P t ω + 1), D i ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => (∑ i ∈ Finset.range (P t ω), Y i ω) / (6 * t))
      atTop (𝓝 ((θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2)) := by
  sorry

end Coelestis.SoftMatter
