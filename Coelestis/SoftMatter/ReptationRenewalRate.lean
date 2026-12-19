import Coelestis.SoftMatter.ReptationExitTime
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

private theorem renewal_time_ratio (T : ℕ → ℝ) (P : ℝ → ℕ) (τ : ℝ)
    (hT : Monotone T) (hAvg : Tendsto (fun n : ℕ => T n / n) atTop (𝓝 τ))
    (hP : ∀ᶠ t : ℝ in atTop, T (P t) ≤ t ∧ t < T (P t + 1)) :
    Tendsto (fun t : ℝ => t / (P t : ℝ)) atTop (𝓝 τ) ∧ Tendsto P atTop atTop := by
  have hInf : Tendsto P atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [hP, eventually_ge_atTop (T m)] with t ht htm
    by_contra! h
    exact (not_lt_of_ge ((hT (by omega : P t + 1 ≤ m)).trans htm)) ht.2
  have hInf1 : Tendsto (fun t => P t + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hInf
  have hPos : ∀ᶠ t : ℝ in atTop, 0 < P t := hInf.eventually (eventually_gt_atTop 0)
  have hi : Tendsto (fun t => ((P t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hInf)
  have hFactor : Tendsto (fun t : ℝ => ((P t + 1 : ℕ) : ℝ) / (P t : ℝ)) atTop (𝓝 1) := by
    have hOne : Tendsto (fun t => 1 + ((P t : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hi
    apply hOne.congr'
    filter_upwards [hPos] with t ht
    have hn : (P t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp [hn]
  have hUpper : Tendsto (fun t => T (P t + 1) / (P t : ℝ)) atTop (𝓝 τ) := by
    rw [← mul_one τ]
    apply ((hAvg.comp hInf1).mul hFactor).congr'
    filter_upwards with t
    change T (P t + 1) / ((P t + 1 : ℕ) : ℝ) *
      (((P t + 1 : ℕ) : ℝ) / (P t : ℝ)) = _
    field_simp [show ((P t + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    <;> ring
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (hAvg.comp hInf) hUpper ?_ ?_, hInf⟩
  · filter_upwards [hP, hPos] with t ht hpos
    exact div_le_div_of_nonneg_right ht.1 (by positivity)
  · filter_upwards [hP, hPos] with t ht hpos
    exact div_le_div_of_nonneg_right ht.2.le (by positivity)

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
  filter_upwards [strong_law_ae_real D hD hDi hDid, strong_law_ae_real Y hY hYi hYid,
    hclock] with ω hDω hYω hω
  obtain ⟨hRatio, hInf⟩ := renewal_time_ratio (fun n => ∑ i ∈ Finset.range n, D i ω)
    (fun t => P t ω) _ (monotone_nat_of_le_succ (fun n => by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (hω.1 n))) hDω hω.2
  refine ((hYω.comp hInf).div (hRatio.const_mul 6)
    (mul_ne_zero (by norm_num) hpos.ne')).congr' ?_
  have hP : ∀ᶠ t : ℝ in atTop, 0 < P t ω := hInf.eventually (eventually_gt_atTop 0)
  filter_upwards [hP, eventually_gt_atTop (0 : ℝ)] with t hp ht
  have hp0 : (P t ω : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change ((∑ i ∈ Finset.range (P t ω), Y i ω) / (P t ω : ℝ)) /
      (6 * (t / (P t ω : ℝ))) = _
  field_simp [hp0, ht.ne']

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
  obtain ⟨hTime, hRate⟩ := reptation_exit_diffusivity hN a b ζ θ ha hζ hθ u hExit r hInt hCorr
  have hp : 0 < ∫ ω, D 0 ω ∂μ := by
    rw [hMeanD, hTime]
    have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
    positivity
  have h := tube_renewal_reward_rate D Y P hD hY hDi hYi hDid hYid hp hclock
  rwa [hMeanD, hMeanY, hRate] at h

end Coelestis.SoftMatter
