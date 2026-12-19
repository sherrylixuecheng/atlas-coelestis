import RBMProof.CriticalTheorem
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProductMeasure

/-!
# SM-36 · Almost-sure trajectory accuracy for common random-batch couplings

For sizes that are eventually at least linear in the sequence index,
the exponent-two hitting-probability estimate is summable. On a common
probability space the Borel–Cantelli lemma then gives eventual trajectory
accuracy, uniformly over the time horizon and particles. The Coulomb and
screened Coulomb corollary uses the input systems and scale assumptions of
the critical random-batch theorem. The common-space realizations, with the
same hitting-event probabilities, are assumed in the common-space theorem.
The product-space theorem constructs these realizations by coordinate
projection from the supplied systems.
-/

namespace Coelestis.StatMech

open Filter MeasureTheory Set RBMProof
open scoped Topology

universe u v

/-- The norm of the difference between one particle and its reference path. -/
noncomputable def randomBatchError {d : ℕ} {K : Space d → Space d} {ρ ν β σ T : ℝ}
    (S : SequenceData d K ρ ν β σ T) (k : ℕ) (w : S.Ω k) (t : ℝ)
    (i : Fin (S.N k)) : ℝ :=
  letI := S.measurableSpace k
  ‖(S.system k).particle t w i - (S.system k).reference t w i‖

/-- An eventual inverse-square bound in system size gives eventual avoidance of
the exceptional events almost surely if sizes eventually dominate the index. -/
theorem random_batch_ae_avoidance {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ → ℕ) (hit : ℕ → Set Ω)
    (hGrowth : ∀ᶠ k in atTop, k + 1 ≤ N k)
    (hDecay : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      μ.real (hit k) ≤ C * (N k : ℝ) ^ (-2 : ℝ)) :
    ∀ᵐ w ∂μ, ∀ᶠ k in atTop, w ∉ hit k := by
  obtain ⟨C, hC, hDecay⟩ := hDecay
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hGrowth.and hDecay)
  have hMajor : Summable (fun k : ℕ => C * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
    have hP : Summable (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).2 hP).mul_left C
  have hSum : Summable (fun k => μ.real (hit k)) := by
    apply (summable_nat_add_iff j).1
    refine ((summable_nat_add_iff j).2 hMajor).of_nonneg_of_le
      (fun _ => ENNReal.toReal_nonneg) ?_
    intro k
    obtain ⟨hg, hd⟩ := hj (k + j) (Nat.le_add_left j k)
    apply hd.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hg) (by norm_num)) hC.le
  apply ae_eventually_notMem
  have hFinite : ∀ k, ENNReal.ofReal (μ.real (hit k)) = μ (hit k) :=
    fun k => ENNReal.ofReal_toReal (measure_ne_top μ (hit k))
  simp_rw [← hFinite]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun k => μ.real (hit k))
    (fun _ => ENNReal.toReal_nonneg) hSum]
  exact ENNReal.ofReal_ne_top

/-- The lifted coupled paths eventually lie within the critical error threshold,
simultaneously for every time and particle, on a common full-measure set. -/
theorem critical_random_batch_ae_accuracy {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) {m : ℝ} (hm : m = 0 ∨ m = 1)
    {ρ ν β α σ T : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 < β) (hCut : β < min 1 (ρ + ν) / (n + 1 : ℝ))
    (hα : 0 < α) (hRate : α < (min 1 (ρ + ν) - ((n : ℝ) - 1) * β) / 2)
    (S : SequenceData.{u} (n + 1) (fun x => c • integratedHeatGradient n m x) ρ ν β σ T)
    (liftSample : ∀ k, Ω → S.Ω k)
    (hGrowth : ∀ᶠ k in atTop, k + 1 ≤ S.N k)
    (hLaw : ∀ k, μ (liftSample k ⁻¹' hitEvent S α k) = S.P k (hitEvent S α k)) :
    ∀ᵐ w ∂μ, (∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
      randomBatchError S k (liftSample k w) t i < (S.N k : ℝ) ^ (-α)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
        randomBatchError S k (liftSample k w) t i < ε) := by
  have hCritical :
      CriticalRate.{u} n (fun x => c • integratedHeatGradient n m x) := by
    rcases hm with rfl | rfl
    · exact (critical_rbm n hn c).1
    · exact (critical_rbm n hn c).2
  obtain ⟨C, hC, hDecay⟩ :=
    hCritical ρ ν β α σ T hσ hT hρ hρ₁ hν hβ hCut hα hRate S 2 (by norm_num)
  have hAvoid := random_batch_ae_avoidance μ S.N
    (fun k => liftSample k ⁻¹' hitEvent S α k) hGrowth
    ⟨C, hC, hDecay.mono fun k hk => by simpa only [Measure.real, hLaw k] using hk⟩
  have hThreshold : Tendsto (fun k => (S.N k : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.comp S.grows)
  filter_upwards [hAvoid] with w hw
  have hBound : ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
      randomBatchError S k (liftSample k w) t i < (S.N k : ℝ) ^ (-α) :=
    hw.mono fun k hk t ht i => lt_of_not_ge fun hi => hk ⟨t, ht, i, hi⟩
  refine ⟨hBound, fun ε hε => ?_⟩
  filter_upwards [hBound, hThreshold.eventually (eventually_lt_nhds hε)] with k hk hsmall
  exact fun t ht i => (hk t ht i).trans hsmall

/-- A countable dense subset detects the trajectory maximum on every continuous path.
Outside those paths, the possible discrepancy is contained in a null set. -/
private theorem hitEvent_nullMeasurable {d : ℕ} {K : Space d → Space d} {ρ ν β σ T : ℝ}
    (S : SequenceData.{u} d K ρ ν β σ T) (hT : 0 ≤ T) (α : ℝ) (k : ℕ) :
    letI := S.measurableSpace k
    NullMeasurableSet (hitEvent S α k) (S.P k) := by
  classical
  let := S.measurableSpace k
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let _ : Countable D := hCount.to_subtype
  let threshold := (S.N k : ℝ) ^ (-α)
  let error := fun i (t : ℝ) (w : S.Ω k) => randomBatchError S k w t i
  let maxSample := fun i w => ⨆ t : D, ENNReal.ofReal (error i t.val.val w)
  let hit := ⋃ i, {w | ENNReal.ofReal threshold ≤ maxSample i w}
  have hm (i : Fin (S.N k)) (t : ℝ) : Measurable (error i t) :=
    (((S.system k).particle_measurable i).comp (measurable_const.prodMk measurable_id)).sub
      (((S.system k).reference_measurable i).comp (measurable_const.prodMk measurable_id))
      |>.norm
  have hHit : MeasurableSet hit :=
    MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const
        (Measurable.iSup fun t : D => (hm i t.val.val).ennreal_ofReal)
  apply hHit.nullMeasurableSet.congr
  filter_upwards [(S.system k).continuous_paths] with w hw
  have hc (i) : ContinuousOn (fun t => error i t w) (Icc 0 T) :=
    ((hw i).1.sub (hw i).2).norm
  change w ∈ hit ↔ w ∈ hitEvent S α k
  simp only [hit, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ (hc i)
    have hUpper : maxSample i w ≤ ENNReal.ofReal (error i t w) :=
      iSup_le fun s : D => ENNReal.ofReal_le_ofReal (hMax s.val.property)
    exact ⟨t, ht, i, (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hi.trans hUpper)⟩
  · rintro ⟨t, ht, i, hi⟩
    have hUpper : ENNReal.ofReal (error i t w) ≤ maxSample i w :=
      hDense.induction
        (P := fun x => ENNReal.ofReal (error i x.val w) ≤ maxSample i w)
        (fun x hx => le_iSup (fun s : D => ENNReal.ofReal (error i s.val.val w)) ⟨x, hx⟩)
        (isClosed_le (ENNReal.continuous_ofReal.comp (hc i).domRestrict) continuous_const) ⟨t, ht⟩
    exact ⟨i, (ENNReal.ofReal_le_ofReal hi).trans hUpper⟩

/-- SM-36.3: Almost-sure uniform accuracy on the countable product of the
supplied probability spaces, using coordinate lifts. -/
theorem critical_random_batch_product_accuracy {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) {m : ℝ} (hm : m = 0 ∨ m = 1)
    {ρ ν β α σ T : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 < β) (hCut : β < min 1 (ρ + ν) / (n + 1 : ℝ))
    (hα : 0 < α) (hRate : α < (min 1 (ρ + ν) - ((n : ℝ) - 1) * β) / 2)
    (S : SequenceData.{u} (n + 1) (fun x => c • integratedHeatGradient n m x) ρ ν β σ T)
    (hGrowth : ∀ᶠ k in atTop, k + 1 ≤ S.N k) :
    letI := S.measurableSpace
    letI := S.probability
    ∀ᵐ w ∂Measure.infinitePi S.P,
      (∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
        randomBatchError S k (w k) t i < (S.N k : ℝ) ^ (-α)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
        randomBatchError S k (w k) t i < ε) := by
  let := S.measurableSpace
  let := S.probability
  exact critical_random_batch_ae_accuracy (Measure.infinitePi S.P) hn c hm
    hσ hT hρ hρ₁ hν hβ hCut hα hRate S (fun k w => w k) hGrowth
    (fun k => (measurePreserving_eval_infinitePi S.P k).measure_preimage
      (hitEvent_nullMeasurable S hT.le α k))

end Coelestis.StatMech
