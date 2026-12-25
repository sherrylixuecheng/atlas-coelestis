import Coelestis.MaterialsResponse.ShockleyQueisserTwoSidedDerivative

/-! Tests for `ShockleyQueisserTwoSidedDerivative` (MR-15).

Known answers: the Planck photon spectrum at `T = 1` and photon energy `log 2` is
`(log 2)² / (2 - 1) = (log 2)²`; with source and cell at the same temperature and equal gain and
emission, the power vanishes at the voltage `v = log 2` where `e^v - 1 = 1` (open circuit).
Witnesses: the two-sided tail derivative at `T = 1`, `g = log 2` is `-(log 2)²`; the gap
derivative of the power for a hot source `T = 2` against a cell at `T = 1` at `g = log 2`,
`v = 1`; and the endpoint-or-stationarity alternative for that source and cell. -/

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Known answer: `planckPhotonSpectrum 1 (log 2) = (log 2)²`. -/
private lemma planck_one_log_two : planckPhotonSpectrum 1 (Real.log 2) = Real.log 2 ^ 2 := by
  rw [planckPhotonSpectrum, div_one, Real.exp_log (by norm_num)]
  norm_num

/-- Known answer: at equal temperatures and `gain = emission`, the power vanishes at `v = log 2`. -/
example (T g : ℝ) : sqPower T T 1 1 g (Real.log 2) = 0 := by
  rw [sqPower, Real.exp_log (by norm_num)]
  ring

/-- Witness: the two-sided tail derivative at a concrete positive gap. -/
example : HasDerivAt (sqPhotonTail 1) (-(Real.log 2 ^ 2)) (Real.log 2) := by
  rw [← planck_one_log_two]
  exact planckPhotonTail_hasDerivAt_twoSided 1 (Real.log 2) one_pos log_two_pos'

/-- Witness: the gap derivative of the power for a hot source against a cold cell. -/
example : HasDerivAt (fun b : ℝ => sqPower 2 1 1 1 b 1)
    (1 * (-1 * planckPhotonSpectrum 2 (Real.log 2) +
      1 * Real.log 2 ^ 2 * (Real.exp 1 - 1))) (Real.log 2) := by
  rw [← planck_one_log_two]
  exact sqPower_hasDerivAt_gap_twoSided 2 1 1 1 (Real.log 2) 1 two_pos one_pos log_two_pos'

/-- Witness: the endpoint-or-stationarity alternative for that source and cell. -/
example : ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
    (g = 0 ∨ 1 * planckPhotonSpectrum 2 g = 1 * planckPhotonSpectrum 1 g * (Real.exp v - 1)) :=
  sq_global_gap_endpoint_or_interior_stationarity_unconditional 2 1 1 1
    two_pos one_pos one_pos one_pos

end Coelestis.MaterialsResponse
