import Coelestis.SoftMatter.TubeRenewalFiniteMean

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
  let S (k : ℕ) (ξ : Ξ) := ∑ i ∈ Finset.range k, X i ξ
  have hProduct (i j : ℕ) : Integrable (fun ξ => X i ξ * X j ξ) ν :=
    (hX i).integrable_mul (hX j)
  have hSq (k : ℕ) : Integrable (fun ξ => S k ξ ^ 2) ν :=
    (memLp_finsetSum (Finset.range k) (fun i _ => hX i)).integrable_sq
  have hCross (k : ℕ) :
      (∫ ξ, ∑ i ∈ Finset.range k, X i ξ * X k ξ ∂ν) = if k = 0 then 0 else c := by
    rw [integral_finsetSum _ (fun i _ => hProduct i k)]
    cases k with
    | zero => simp
    | succ k =>
        rw [Finset.sum_range_succ, hAdjacent k, ite_eq_right (Nat.succ_ne_zero k)]
        have hZero : (∑ i ∈ Finset.range k, ∫ ξ, X i ξ * X (k + 1) ξ ∂ν) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact hOffBand i (k + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))
        rw [hZero, zero_add]
  constructor
  · rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp [hMean]
  · change (∫ ξ, S n ξ ^ 2 ∂ν) = (n : ℝ) * v + 2 * ((n - 1 : ℕ) : ℝ) * c
    induction n with
    | zero => simp [S]
    | succ n ih =>
        have hExpand (ξ : Ξ) : S (n + 1) ξ ^ 2 =
            S n ξ ^ 2 + 2 * (∑ i ∈ Finset.range n, X i ξ * X n ξ) + X n ξ ^ 2 := by
          simp only [S, Finset.sum_range_succ, ← Finset.sum_mul]
          ring
        have hCrossInt : Integrable (fun ξ => ∑ i ∈ Finset.range n, X i ξ * X n ξ) ν :=
          integrable_finsetSum _ (fun i _ => hProduct i n)
        have hAddSquare :
            (∫ ξ, S n ξ ^ 2 + 2 * (∑ i ∈ Finset.range n, X i ξ * X n ξ) + X n ξ ^ 2 ∂ν) =
              (∫ ξ, S n ξ ^ 2 + 2 * (∑ i ∈ Finset.range n, X i ξ * X n ξ) ∂ν) +
                ∫ ξ, X n ξ ^ 2 ∂ν :=
          integral_add ((hSq n).add (hCrossInt.const_mul 2)) (hX n).integrable_sq
        have hAddCross : (∫ ξ, S n ξ ^ 2 + 2 * (∑ i ∈ Finset.range n, X i ξ * X n ξ) ∂ν) =
            (∫ ξ, S n ξ ^ 2 ∂ν) + (∫ ξ, 2 * (∑ i ∈ Finset.range n, X i ξ * X n ξ) ∂ν) :=
          integral_add (hSq n) (hCrossInt.const_mul 2)
        simp_rw [hExpand]
        rw [hAddSquare, hAddCross, integral_const_mul, ih, hCross, hVar]
        cases n with
        | zero => simp
        | succ k =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.cast_succ]
            ring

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
  let m := ∫ ω, D 0 ω ∂μ
  let avg (t : ℝ) := ∫ ω, (P t ω : ℝ) ∂μ
  let e (t : ℝ) (ω : Ω) : ℝ := if P t ω = 0 then 0 else 1
  let defect (t : ℝ) := ∫ ω, e t ω ∂μ
  obtain ⟨hCount, hRate⟩ := tube_mean_renewal_count_finite_mean D P hDm hDi hDid hD hm hP hClock
  have hIndicatorBound (t : ℝ) (ω : Ω) : ‖e t ω‖ ≤ 1 := by
    unfold e
    split_ifs <;> norm_num
  have hIndicator (t : ℝ) : Integrable (e t) μ := by
    have hMeas : Measurable (e t) :=
      (Measurable.of_discrete (f := fun n : ℕ => if n = 0 then (0 : ℝ) else 1)).comp (hP t)
    exact (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable
      (Eventually.of_forall (hIndicatorBound t))
  have hDefectBound (t : ℝ) : ‖defect t‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm (e t)).trans ?_
    simpa using integral_mono (hIndicator t).norm (integrable_const (1 : ℝ)) (hIndicatorBound t)
  have hDefect : Tendsto (fun t : ℝ => defect t / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_div, Real.norm_of_nonneg ht.le, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (hDefectBound t) ht.le
  have hMSD (t : ℝ) (ht : 0 ≤ t) :
      tubeNetMSD μ ν P X t = (v + 2 * c) * avg t - (2 * c) * defect t := by
    have hPoint (ω : Ω) :
        (∫ ξ, (∑ i ∈ Finset.range (P t ω), X i ξ) ^ 2 ∂ν) =
          (v + 2 * c) * (P t ω : ℝ) - (2 * c) * e t ω := by
      rw [(tube_correlated_step_sum_sq X v c hX hMean hVar hAdjacent hOffBand (P t ω)).2]
      dsimp only [e]
      cases h : P t ω with
      | zero => norm_num
      | succ n =>
          simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
          ring
    unfold tubeNetMSD
    simp_rw [hPoint]
    rw [integral_sub ((hCount t ht).const_mul _) ((hIndicator t).const_mul _),
      integral_const_mul, integral_const_mul]
  have hLimit : Tendsto (fun t : ℝ => (v + 2 * c) / 2 * (avg t / t) - c * (defect t / t))
      atTop (𝓝 (((v + 2 * c) / 2) * (1 / m) - c * 0)) :=
    (hRate.const_mul ((v + 2 * c) / 2)).sub (hDefect.const_mul c)
  have hValue : ((v + 2 * c) / 2) * (1 / m) - c * 0 = (v + 2 * c) / (2 * m) := by
    rw [mul_zero, sub_zero]
    field_simp [show m ≠ 0 from hm.ne']
  rw [hValue] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hMSD t ht.le]
  field_simp [ht.ne']

end Coelestis.SoftMatter
