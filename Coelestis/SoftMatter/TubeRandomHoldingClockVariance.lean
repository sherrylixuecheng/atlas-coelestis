import Coelestis.SoftMatter.TubeRandomHoldingClock
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# PS-11 · Second moment and variance of the random holding clock

The independent fair-coin path and product holding clock are those of PS-83.
Assume the holds are almost surely finite with a square-integrable real
duration, and assume square integrability of the actual real step count.
For a fixed finite exit path the physical duration is the sum of the holds
through the absorbing step. Integrating its conditional second moment gives
the step-count second moment times the squared holding mean, plus the mean
step count times the holding variance. Centering gives the corresponding
variance decomposition. The discrete second moment is an input, independent
of how it is computed. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Coelestis.SoftMatter

private theorem clockVariance_cap_measurable (m i n : ℕ) :
    Measurable (fun path : ℕ → Bool ↦ tubeCoinCappedExit m i (fun k : Fin n ↦ path k.val)) :=
  (measurable_of_countable _).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)

private theorem clockVariance_exit_measurable (m i : ℕ) : Measurable (tubeCoinExit m i) :=
  Measurable.iSup fun n ↦ (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp
    (clockVariance_cap_measurable m i n)

private theorem clockVariance_physical_measurable (m i : ℕ) : Measurable (tubeCoinPhysicalExit m i) := by
  apply Measurable.iSup
  intro n
  have hSum : Measurable (fun z : ℕ × (ℕ → ℝ≥0∞) ↦ ∑ k ∈ Finset.range z.1, z.2 k) :=
    measurable_from_prod_countable_right fun c => by
      change Measurable (fun y : ℕ → ℝ≥0∞ ↦ ∑ k ∈ Finset.range c, y k)
      exact Finset.measurable_fun_sum _ (fun k _ ↦ measurable_pi_apply k)
  exact hSum.comp (((clockVariance_cap_measurable m i n).comp measurable_fst).prodMk measurable_snd)

private theorem clockVariance_exit_eq_finite_sum (m i : ℕ) (path : ℕ → Bool)
    (hPath : tubeCoinExit m i path < ∞) :
    ∃ n : ℕ, tubeCoinExit m i path = n ∧
      ∀ holds : ℕ → ℝ≥0∞,
        tubeCoinPhysicalExit m i (path, holds) = ∑ k ∈ Finset.range n, holds k := by
  let cap (r : ℕ) := tubeCoinCappedExit m i (fun k : Fin r ↦ path k.val)
  obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt hPath.ne
  have hFin : (Set.range cap).Finite := (Set.finite_Iic b).subset (by
    rintro _ ⟨r, rfl⟩
    exact le_of_lt (by exact_mod_cast (le_iSup (fun n : ℕ => (cap n : ℝ≥0∞)) r).trans_lt hb))
  obtain ⟨_, ⟨r, rfl⟩, hMax⟩ := hFin.exists_maximal (Set.range_nonempty cap)
  have hLe (s : ℕ) : cap s ≤ cap r :=
    le_of_not_gt fun h => h.not_ge (hMax (Set.mem_range_self s) h.le)
  refine ⟨cap r, ?_, ?_⟩
  · exact le_antisymm (iSup_le fun s ↦ by exact_mod_cast hLe s)
      (le_iSup (fun s : ℕ => (cap s : ℝ≥0∞)) r)
  · intro holds
    change (⨆ s : ℕ, ∑ k ∈ Finset.range (cap s), holds k) = _
    exact le_antisymm (iSup_le fun s ↦ Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.mpr (hLe s))) (le_iSup (fun s => ∑ k ∈ Finset.range (cap s), holds k) r)

private theorem clockVariance_finite_prefix_moment (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHold : MemLp ENNReal.toReal 2 ν) (n : ℕ) :
    let ρ := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let S (holds : ℕ → ℝ≥0∞) := ∑ k ∈ Finset.range n, (holds k).toReal
    MemLp S 2 ρ ∧ (∫ holds, S holds ^ 2 ∂ρ) =
      (∫ t, t.toReal ∂ν) ^ 2 * (n : ℝ) ^ 2 + variance ENNReal.toReal ν * n := by
  dsimp only
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let H (k : ℕ) (holds : ℕ → ℝ≥0∞) := (holds k).toReal
  let S (holds : ℕ → ℝ≥0∞) := ∑ k ∈ Finset.range n, H k holds
  let μ : ℝ := ∫ t, t.toReal ∂ν
  let σ : ℝ := variance ENNReal.toReal ν
  let _ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hPres (k : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k
  have hLp (k : ℕ) : MemLp (H k) 2 ρ := hHold.comp_measurePreserving (hPres k)
  have hMean (k : ℕ) : (∫ holds, H k holds ∂ρ) = μ := by
    have h := integral_map (μ := ρ) (hPres k).measurable.aemeasurable
      (f := ENNReal.toReal) ENNReal.measurable_toReal.aestronglyMeasurable
    rw [(hPres k).map_eq] at h
    exact h.symm
  have hVariance (k : ℕ) : variance (H k) ρ = σ := by
    have h := variance_map (μ := ρ) (X := ENNReal.toReal) ENNReal.measurable_toReal.aemeasurable
      (hPres k).measurable.aemeasurable
    rw [(hPres k).map_eq] at h
    exact h.symm
  have hIndep : iIndepFun H ρ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
  have hEq : (∑ k ∈ Finset.range n, H k) = S := funext fun holds ↦ Finset.sum_apply holds _ _
  have hSLp : MemLp S 2 ρ := by
    rw [← hEq]
    exact memLp_finsetSum' _ (fun k _ => hLp k)
  have hSMean : (∫ holds, S holds ∂ρ) = (n : ℝ) * μ := by
    change (∫ holds, ∑ k ∈ Finset.range n, H k holds ∂ρ) = (n : ℝ) * μ
    rw [integral_finsetSum _ (fun k _ ↦ (hLp k).integrable (by norm_num))]
    simp [hMean, nsmul_eq_mul]
  have hSVar : variance S ρ = (n : ℝ) * σ := by
    rw [← hEq, IndepFun.variance_sum (fun k _ ↦ hLp k) (fun k _ j _ hkj ↦ hIndep.indepFun hkj)]
    simp [hVariance, nsmul_eq_mul]
  change MemLp S 2 ρ ∧ (∫ holds, S holds ^ 2 ∂ρ) = μ ^ 2 * (n : ℝ) ^ 2 + σ * n
  refine ⟨hSLp, ?_⟩
  rw [variance_eq_sub hSLp, hSMean] at hSVar
  simp only [Pi.pow_apply] at hSVar
  nlinarith only [hSVar]

/-- The actual product-space clock is square integrable, with its second moment
equal to the count second moment scaled by the squared holding mean plus the
holding variance times the mean count. -/
theorem tube_coin_physical_exit_second_moment (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hFinite : ∀ᵐ t ∂ν, t < ∞) (hHold : MemLp ENNReal.toReal 2 ν)
    (m i : ℕ) (hm : 0 < m) (hi : i ≤ m)
    (hCount : MemLp (fun path ↦ (tubeCoinExit m i path).toReal) 2 tubeCoinPathMeasure) :
    MemLp (fun state ↦ (tubeCoinPhysicalExit m i state).toReal) 2 (tubeCoinClockMeasure ν) ∧
      (∫ state, (tubeCoinPhysicalExit m i state).toReal ^ 2 ∂tubeCoinClockMeasure ν) =
        (∫ t, t.toReal ∂ν) ^ 2 * (∫ path, (tubeCoinExit m i path).toReal ^ 2 ∂tubeCoinPathMeasure) +
          variance ENNReal.toReal ν * ((i : ℝ) * ((m : ℝ) - i)) := by
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P := tubeCoinPathMeasure
  let X (state : (ℕ → Bool) × (ℕ → ℝ≥0∞)) := (tubeCoinPhysicalExit m i state).toReal
  let N (path : ℕ → Bool) := (tubeCoinExit m i path).toReal
  let μ : ℝ := ∫ t, t.toReal ∂ν
  let σ : ℝ := variance ENNReal.toReal ν
  let M : ℝ := (i : ℝ) * ((m : ℝ) - i)
  let _ : IsProbabilityMeasure P := by unfold P tubeCoinPathMeasure; infer_instance
  let _ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hNae : ∀ᵐ path ∂P, tubeCoinExit m i path < ∞ := by
    apply ae_lt_top' (clockVariance_exit_measurable m i).aemeasurable
    change (∫⁻ path, tubeCoinExit m i path ∂tubeCoinPathMeasure) ≠ ∞
    rw [tube_coin_exit_lintegral m hm i hi]
    exact ENNReal.ofReal_ne_top
  have hNMean : (∫ path, N path ∂P) = M := by
    rw [show (∫ path, N path ∂P) = _ from
      integral_toReal (clockVariance_exit_measurable m i).aemeasurable hNae]
    rw [tube_coin_exit_lintegral m hm i hi, ENNReal.toReal_ofReal]
    exact mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr (Nat.cast_le.mpr hi))
  have hAll : ∀ᵐ holds ∂ρ, ∀ k : ℕ, holds k < ∞ := by
    refine ae_all_iff.2 fun k ↦ ?_
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).quasiMeasurePreserving.ae hFinite
  have hInner : ∀ᵐ path ∂P,
      Integrable (fun holds ↦ X (path, holds) ^ 2) ρ ∧
        (∫ holds, X (path, holds) ^ 2 ∂ρ) = μ ^ 2 * N path ^ 2 + σ * N path := by
    filter_upwards [hNae] with path hp
    obtain ⟨n, hCountPath, hPhysical⟩ := clockVariance_exit_eq_finite_sum m i path hp
    have hEq : (fun holds ↦ X (path, holds) ^ 2) =ᵐ[ρ]
        (fun holds ↦ (∑ k ∈ Finset.range n, (holds k).toReal) ^ 2) := by
      filter_upwards [hAll] with holds hHolds
      change (tubeCoinPhysicalExit m i (path, holds)).toReal ^ 2 = _
      rw [hPhysical holds, ENNReal.toReal_sum (fun k _ ↦ (hHolds k).ne)]
    obtain ⟨hLp, hMom⟩ := clockVariance_finite_prefix_moment ν hHold n
    refine ⟨((memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp).congr hEq.symm, ?_⟩
    rw [integral_congr_ae hEq, hMom, show N path = n from by
      rw [show N path = (tubeCoinExit m i path).toReal from rfl, hCountPath, ENNReal.toReal_natCast]]
  have hPoly : Integrable (fun path ↦ μ ^ 2 * N path ^ 2 + σ * N path) P :=
    (((memLp_two_iff_integrable_sq hCount.aestronglyMeasurable).mp hCount).const_mul _).add
      ((hCount.integrable (by norm_num)).const_mul _)
  have hXMeas : Measurable X :=
    ENNReal.measurable_toReal.comp (clockVariance_physical_measurable m i)
  have hXSq : Integrable (fun state ↦ X state ^ 2) (P.prod ρ) := by
    refine (integrable_prod_iff (hXMeas.pow_const 2).aestronglyMeasurable).2
      ⟨hInner.mono (fun _ h ↦ h.1), hPoly.congr ?_⟩
    filter_upwards [hInner] with path hp
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp.2.symm
  change MemLp X 2 (P.prod ρ) ∧
    (∫ state, X state ^ 2 ∂P.prod ρ) = μ ^ 2 * (∫ path, N path ^ 2 ∂P) + σ * M
  refine ⟨(memLp_two_iff_integrable_sq hXMeas.aestronglyMeasurable).2 hXSq, ?_⟩
  rw [integral_prod _ hXSq, integral_congr_ae (hInner.mono (fun _ h ↦ h.2))]
  rw [integral_add (((memLp_two_iff_integrable_sq hCount.aestronglyMeasurable).mp hCount).const_mul _)
    ((hCount.integrable (by norm_num)).const_mul _), integral_const_mul, integral_const_mul, hNMean]

/-- Independent randomness of the holding times adds the holding variance
times the mean exit count to the rescaled step-count variance. -/
theorem tube_coin_physical_exit_variance (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hFinite : ∀ᵐ t ∂ν, t < ∞) (hHold : MemLp ENNReal.toReal 2 ν)
    (m i : ℕ) (hm : 0 < m) (hi : i ≤ m)
    (hCount : MemLp (fun path ↦ (tubeCoinExit m i path).toReal) 2 tubeCoinPathMeasure) :
    variance (fun state ↦ (tubeCoinPhysicalExit m i state).toReal) (tubeCoinClockMeasure ν) =
      (∫ t, t.toReal ∂ν) ^ 2 * variance (fun path ↦ (tubeCoinExit m i path).toReal)
        tubeCoinPathMeasure + variance ENNReal.toReal ν * ((i : ℝ) * ((m : ℝ) - i)) := by
  let _ : IsProbabilityMeasure tubeCoinPathMeasure := by unfold tubeCoinPathMeasure; infer_instance
  let _ : IsProbabilityMeasure (tubeCoinClockMeasure ν) := by
    unfold tubeCoinClockMeasure
    infer_instance
  have hHoldingAE : (fun t : ℝ≥0∞ ↦ ENNReal.ofReal t.toReal) =ᵐ[ν] fun t ↦ t := by
    filter_upwards [hFinite] with t ht using ENNReal.ofReal_toReal ht.ne
  have hHoldMean : (∫⁻ t, t ∂ν) ≠ ∞ := by
    rw [← lintegral_congr_ae hHoldingAE,
      ← ofReal_integral_eq_lintegral_ofReal (hHold.integrable (by norm_num))
        (Filter.Eventually.of_forall (fun _ ↦ ENNReal.toReal_nonneg))]
    exact ENNReal.ofReal_ne_top
  have hHoldingReal : (∫ t, t.toReal ∂ν) = (∫⁻ t, t ∂ν).toReal :=
    integral_toReal measurable_id.aemeasurable hFinite
  have hMean := (tube_coin_physical_exit_integral ν hHoldMean m i hm hi).2.2
  obtain ⟨hLp, hSecond⟩ := tube_coin_physical_exit_second_moment ν hFinite hHold m i hm hi hCount
  have hStepMean : (∫ path, (tubeCoinExit m i path).toReal ∂tubeCoinPathMeasure) =
      ((i : ℝ) * ((m : ℝ) - i)) := by
    have hEq := tube_coin_exit_lintegral m hm i hi
    have hAE := ae_lt_top' (clockVariance_exit_measurable m i).aemeasurable
      (by rw [hEq]; exact ENNReal.ofReal_ne_top)
    rw [integral_toReal (clockVariance_exit_measurable m i).aemeasurable hAE, hEq,
      ENNReal.toReal_ofReal]
    exact mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr (Nat.cast_le.mpr hi))
  rw [variance_eq_sub hLp, variance_eq_sub hCount]
  simp only [Pi.pow_apply]
  rw [hSecond, hMean, hStepMean, ← hHoldingReal]
  ring

end Coelestis.SoftMatter
