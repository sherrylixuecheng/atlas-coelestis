import Coelestis.SoftMatter.TubeRandomHoldingClockVariance

/-! The width-two midpoint exits in one toss. For a holding time equally
likely to be one or three, all the physical exit-time variance comes from
the holding law, and the second moment is five. -/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private noncomputable def half : I := Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)
private noncomputable def holds : Measure ℝ≥0∞ := bernoulliMeasure 1 3 half
private instance holdsProbability : IsProbabilityMeasure holds := by
  unfold holds
  infer_instance

private theorem count_eq_one (path : ℕ → Bool) : tubeCoinExit 2 1 path = 1 := by
  unfold tubeCoinExit
  have hCap (n : ℕ) :
      tubeCoinCappedExit 2 1 (fun k : Fin (n + 1) ↦ path k.val) = 1 := by
    cases n with
    | zero => simp [tubeCoinCappedExit]
    | succ n => cases h : path 0 <;> norm_num [tubeCoinCappedExit, h]
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · cases n with
    | zero => simp [tubeCoinCappedExit]
    | succ n => simp [hCap n]
  · have hLe := le_iSup
      (fun n : ℕ ↦ (tubeCoinCappedExit 2 1 (fun k : Fin n ↦ path k.val) : ℝ≥0∞)) 1
    have hOne : (tubeCoinCappedExit 2 1 (fun k : Fin 1 ↦ path k.val) : ℝ≥0∞) = 1 := by
      exact_mod_cast hCap 0
    rw [hOne] at hLe
    exact hLe

example :
    variance (fun state ↦ (tubeCoinPhysicalExit 2 1 state).toReal) (tubeCoinClockMeasure holds) = 1 ∧
      (∫ state, (tubeCoinPhysicalExit 2 1 state).toReal ^ 2 ∂tubeCoinClockMeasure holds) = 5 := by
  let _ : IsProbabilityMeasure tubeCoinPathMeasure := by unfold tubeCoinPathMeasure; infer_instance
  have hHold : MemLp ENNReal.toReal 2 holds := by
    apply (memLp_two_iff_integrable_sq ENNReal.measurable_toReal.aestronglyMeasurable).2
    exact integrable_bernoulliMeasure _ _ _ _
  have hFin : ∀ᵐ t ∂holds, t < ∞ := by
    unfold holds
    rw [bernoulliMeasure_def, ae_add_measure_iff]
    have hMeas : MeasurableSet {t : ℝ≥0∞ | t < ∞} :=
      measurableSet_lt measurable_id measurable_const
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hMeas).2 (by norm_num)) _,
      Measure.ae_smul_measure ((ae_dirac_iff hMeas).2 (by norm_num)) _⟩
  have hCountEq : (fun path ↦ (tubeCoinExit 2 1 path).toReal) = fun _ ↦ (1 : ℝ) := by
    funext path
    simp [count_eq_one]
  have hCount : MemLp (fun path ↦ (tubeCoinExit 2 1 path).toReal) 2 tubeCoinPathMeasure := by
    rw [hCountEq]
    exact memLp_const _
  have hVar := tube_coin_physical_exit_variance holds hFin hHold 2 1 (by norm_num) (by norm_num) hCount
  have hHoldVar : variance ENNReal.toReal holds = 1 := by
    rw [variance_eq_sub hHold]
    simp only [Pi.pow_apply]
    unfold holds
    rw [integral_bernoulliMeasure, integral_bernoulliMeasure]
    norm_num [half, Set.projIcc, smul_eq_mul]
  have hOne (path : ℕ → Bool) : (tubeCoinExit 2 1 path).toReal = 1 :=
    congrFun hCountEq path
  have hStepVar : variance (fun path ↦ (tubeCoinExit 2 1 path).toReal) tubeCoinPathMeasure = 0 := by
    rw [variance_eq_sub hCount]
    norm_num [Pi.pow_apply, hOne]
  constructor
  · norm_num [hStepVar, hHoldVar] at hVar
    exact hVar
  · have hSecond :=
      (tube_coin_physical_exit_second_moment holds hFin hHold 2 1
        (by norm_num) (by norm_num) hCount).2
    have hMean : ∫ t, t.toReal ∂holds = 2 := by
      unfold holds
      rw [integral_bernoulliMeasure]
      norm_num [half, Set.projIcc, smul_eq_mul]
    simp_rw [hOne] at hSecond
    norm_num [hMean, hHoldVar] at hSecond
    exact hSecond

end CoelestisTest.SoftMatter
