import Coelestis.SoftMatter.TubeRandomHoldingClock

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private noncomputable def half : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)

private noncomputable def waitLaw : Measure ℝ≥0∞ := bernoulliMeasure 0 4 half

private theorem waitMean : (∫⁻ t, t ∂waitLaw) = 2 := by
  have hHalfSym : unitInterval.toNNReal (unitInterval.symm half) = (2 : NNReal)⁻¹ := by
    apply NNReal.eq
    change 1 - max 0 (min 1 (1 / 2 : ℝ)) = _
    norm_num
  rw [waitLaw, bernoulliMeasure_def, lintegral_add_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_zero, zero_add, hHalfSym]
  norm_num [ENNReal.smul_def, ← ENNReal.coe_inv]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

-- A one-step path uses the first hold and does not add a hold after absorption.
example : tubeCoinPhysicalExit 2 1 (fun _ ↦ true, fun _ ↦ 4) = 4 := by
  unfold tubeCoinPhysicalExit
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n with
    | zero => norm_num [tubeCoinCappedExit]
    | succ n => cases n <;> norm_num [tubeCoinCappedExit]
  · refine le_iSup_of_le 1 ?_
    norm_num [tubeCoinCappedExit]

-- Here the mean step count is three and the nonconstant holding law has mean two.
example :
    let _ : IsProbabilityMeasure waitLaw := by unfold waitLaw; infer_instance
    (∫ state, (tubeCoinPhysicalExit 4 1 state).toReal ∂tubeCoinClockMeasure waitLaw) = 6 := by
  let _ : IsProbabilityMeasure waitLaw := by unfold waitLaw; infer_instance
  change (∫ state, (tubeCoinPhysicalExit 4 1 state).toReal ∂tubeCoinClockMeasure waitLaw) = 6
  have h := tube_coin_physical_exit_integral waitLaw (by rw [waitMean]; simp) 4 1
    (by norm_num) (by norm_num)
  norm_num [waitMean] at h
  exact h.2.2

end CoelestisTest.SoftMatter
