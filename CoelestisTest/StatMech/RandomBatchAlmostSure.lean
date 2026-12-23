import Coelestis.StatMech.RandomBatchAlmostSure

/-!
# Random-batch almost-sure accuracy tests

A positive-probability early hit is compatible with eventual avoidance. Given the
individual coupled systems in SequenceData, their product probability has the required
hitting-event marginals. The numerical scales are checked independently.
-/

set_option autoImplicit false

namespace CoelestisTest.StatMech

open Coelestis.StatMech Filter MeasureTheory Set

local instance : MeasurableSpace PUnit := ⊤

private def trial : ℕ → Set PUnit := fun k => if k = 0 then univ else ∅

example : (Measure.dirac PUnit.unit) (trial 0) = 1 := by simp [trial]

example : ∀ᵐ w ∂(Measure.dirac PUnit.unit), ∀ᶠ k in atTop, w ∉ trial k := by
  apply random_batch_ae_avoidance _ (fun k => k + 1)
  · exact Eventually.of_forall fun _ => le_rfl
  · refine ⟨1, one_pos, eventually_atTop.mpr ⟨1, ?_⟩⟩
    intro k hk
    have hne : k ≠ 0 := by omega
    simpa [trial, hne] using
      (Real.rpow_nonneg (show 0 ≤ ((k + 1 : ℕ) : ℝ) by positivity) (-2 : ℝ))

open RBMProof
open scoped Topology

universe u

private def exampleSize (k : ℕ) : ℕ := 2 * (k + 2)

example : Tendsto exampleSize atTop atTop ∧
    (∀ k, k + 1 ≤ exampleSize k) ∧
    (∀ k, 2 ≤ exampleSize k ∧ exampleSize k ≤ exampleSize k ∧
      exampleSize k ∣ exampleSize k ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2) ∧
    Comparable (fun k => (exampleSize k : ℝ)) (fun k => (exampleSize k : ℝ) ^ (1 : ℝ)) ∧
    Comparable (fun _ => 1) (fun k => (exampleSize k : ℝ) ^ (-(0 : ℝ))) := by
  have hGrowth (k : ℕ) : k + 1 ≤ exampleSize k := by unfold exampleSize; omega
  refine ⟨tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hGrowth k)) tendsto_id,
    hGrowth, ?_, ?_, ?_⟩
  · exact fun k => ⟨by unfold exampleSize; omega, le_rfl, dvd_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun k => by simp⟩
  · exact ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun k => by simp⟩

-- Dimension two with diffusion one, horizon two and cutoff and error exponents one quarter.
example : (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
    (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 4 ∧
    (1 / 4 : ℝ) < min 1 (1 + 0) / (1 + 1) ∧
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < (min 1 (1 + 0) - (1 - 1) * (1 / 4)) / 2 := by
  norm_num

-- `randomBatchError` is a distance, hence nonnegative for any coupled system.
example (S : SequenceData.{u} 2 (fun x => (1 : ℝ) • integratedHeatGradient 1 0 x)
      1 0 (1 / 4) 1 2) (k : ℕ) (w : S.Ω k) (t : ℝ) (i : Fin (S.N k)) :
    0 ≤ randomBatchError S k w t i := by
  unfold randomBatchError
  exact norm_nonneg _

example (S : SequenceData.{u} 2 (fun x => (1 : ℝ) • integratedHeatGradient 1 0 x)
      1 0 (1 / 4) 1 2)
    (hSize : ∀ k, S.N k = exampleSize k) :
    letI := S.measurableSpace
    letI := S.probability
    ∀ᵐ w ∂Measure.infinitePi S.P, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 2, ∀ i,
      randomBatchError S k (w k) t i < 1 / 10 := by
  let := S.measurableSpace
  let := S.probability
  have hGrowth : ∀ᶠ k in atTop, k + 1 ≤ S.N k := Eventually.of_forall fun k => by
    rw [hSize, exampleSize]
    omega
  have hAccuracy := critical_random_batch_product_accuracy (n := 1) (m := 0) (α := 1 / 4)
    (by decide) 1 (Or.inl rfl)
    (ρ := 1) (ν := 0) (β := 1 / 4) (σ := 1) (T := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    S hGrowth
  filter_upwards [hAccuracy] with w hw
  exact hw.2 (1 / 10) (by norm_num)

end CoelestisTest.StatMech
