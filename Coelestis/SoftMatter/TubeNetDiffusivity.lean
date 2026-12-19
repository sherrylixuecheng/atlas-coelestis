import Coelestis.SoftMatter.ReptationRenewalRate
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
  have hInt (i : ℕ) : Integrable (X i) ν := (hX i).integrable (by norm_num)
  have hSumInt : Integrable (∑ i ∈ Finset.range n, X i) ν :=
    integrable_finsetSum' _ (fun i _ => hInt i)
  have hsum : (∫ ξ, (∑ i ∈ Finset.range n, X i) ξ ∂ν) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    simp [hMean]
  have hv := IndepFun.variance_sum (s := Finset.range n) (fun i _ => hX i)
    (fun _ _ _ _ hij => hXi hij)
  rw [variance_of_integral_eq_zero hSumInt.aemeasurable hsum] at hv
  have hvar (i : ℕ) : variance (X i) ν = v :=
    (variance_of_integral_eq_zero (hX i).aemeasurable (hMean i)).trans (hVar i)
  simp only [hvar,
    Finset.sum_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hv
  exact hv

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
  let F := fun (t : ℝ) (ω : Ω) => (P t ω : ℝ) * v / (2 * t)
  have hclock' : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧
      ∀ᶠ t : ℝ in atTop, (∑ i ∈ Finset.range (P t ω), D i ω) ≤ t ∧
        t < ∑ i ∈ Finset.range (P t ω + 1), D i ω := by
    filter_upwards [hclock] with ω hω
    exact ⟨fun i => hδ.le.trans (hω.1 i),
      (eventually_gt_atTop (0 : ℝ)).mono (fun t ht => hω.2 t ht)⟩
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => F t ω) atTop
      (𝓝 (v / (2 * ∫ ω, D 0 ω ∂μ))) := by
    have he := tube_renewal_reward_rate D (fun _ _ => 3 * v) P hD (integrable_const _)
      hDi (fun _ _ _ => indepFun_const_left _ _) hDid
      (fun _ => .refl aemeasurable_const) hpos hclock'
    filter_upwards [he] with ω hω
    have hfun : (fun t : ℝ => (∑ _ ∈ Finset.range (P t ω), 3 * v) / (6 * t)) =
        fun t : ℝ => F t ω := by
      funext t
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, F]
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht] <;> ring
    have hvalue : (∫ _ : Ω, 3 * v ∂μ) / (6 * ∫ ω, D 0 ω ∂μ) =
        v / (2 * ∫ ω, D 0 ω ∂μ) := by
      simp only [integral_const, probReal_univ, one_smul]
      field_simp [hpos.ne'] <;> ring
    rwa [hfun, hvalue] at hω
  have hMeas (t : ℝ) : Measurable (F t) := by
    have hc : Measurable (fun n : ℕ => (n : ℝ)) := Measurable.of_discrete
    exact (((hc.comp (hP t)).mul_const v).div_const (2 * t))
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ ω ∂μ, ‖F t ω‖ ≤ v / (2 * δ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [hclock] with ω hω
    have hc : (P t ω : ℝ) * δ ≤ t := by
      apply le_trans _ (hω.2 t ht).1
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.range (P t ω)) (fun i _ => hω.1 i))
    rw [Real.norm_of_nonneg (show 0 ≤ F t ω by dsimp [F]; positivity)]
    dsimp [F]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * t) (by positivity : 0 < 2 * δ)).2
    nlinarith [mul_le_mul_of_nonneg_right hc hv]
  have hIntLim := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ : Ω => v / (2 * ∫ ω, D 0 ω ∂μ)) (fun _ : Ω => v / (2 * δ))
    (Eventually.of_forall fun t => (hMeas t).aestronglyMeasurable)
    hbound (integrable_const _) hlim
  have hfun (t : ℝ) : (∫ ω, F t ω ∂μ) = tubeNetMSD μ ν P X t / (2 * t) := by
    unfold tubeNetMSD
    simp_rw [tube_step_sum_sq X v hX hXi hMean hVar]
    simp only [F, integral_div]
  simpa only [hfun, integral_const, probReal_univ, one_smul] using hIntLim

/-- The renewal diffusivity gives the inverse-square law when the mean wait
is the fixed-tube midpoint exit time and the coordinate variance is the
isotropic ideal-coil value. -/
theorem tube_net_fixed_model_ratio (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ)
    (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ) (u : ℕ → ℝ)
    (hExit : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u) :
    ((N : ℝ) * b ^ 2 / 3) / (2 * u N) =
      (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2 := by
  rw [tubeExitMean_midpoint_rouse N hN a ζ θ u hExit]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [ha.ne', hζ.ne', hθ.ne', hNr] <;> ring

end Coelestis.SoftMatter
