import Coelestis.MaterialsResponse.ShockleyQueisserInteriorGap

/-! Tests for MR-15, interior optimal band gap. -/

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

/-- Known answer: at energy `log 2` (unit temperature) the Bose denominator equals one, so the
photon-number spectrum is `(log 2)²`. -/
example : planckPhotonSpectrum 1 (Real.log 2) = Real.log 2 ^ 2 := by
  unfold planckPhotonSpectrum
  rw [div_one, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Non-vacuity: a source twice as hot as the cell, with unit prefactors and unit incident
power, satisfies every hypothesis of the headline. Here `a = 2` and the condition reads
`3 (1 + log 3) < 9`. The headline then yields a strictly positive optimal gap at which the
band-gap balance holds. -/
example : ∃ g v : ℝ, 0 < g ∧ 0 < v ∧
    (1 : ℝ) * planckPhotonSpectrum 2 g =
      1 * planckPhotonSpectrum 1 g * (Real.exp v - 1) := by
  have hlog : Real.log 3 < 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
    linarith
  have h3 : (1 : ℝ) + 1 * 2 / (1 * 1) = 3 := by norm_num
  have h8 : (1 : ℝ) * 2 / (1 * 1) * (2 / 1) ^ 2 = 8 := by norm_num
  have hHot : (1 + (1 : ℝ) * 2 / (1 * 1)) * (1 + Real.log (1 + (1 : ℝ) * 2 / (1 * 1))) <
      1 + (1 : ℝ) * 2 / (1 * 1) * (2 / 1) ^ 2 := by
    rw [h3, h8]
    linarith
  obtain ⟨g, v, hg, hv, -, hBalance, -⟩ :=
    sq_global_efficiency_maximum_interior_gap_of_temperatures 2 1 1 1 1
      two_pos one_pos one_pos one_pos one_pos hHot
  exact ⟨g, v, hg, hv, hBalance⟩

/-- The zero-gap condition is substantive: at equal source and cell temperatures with unit
prefactors it fails (`2 (1 + log 2) ≥ 2`), matching the physics that the maximum then sits at
zero gap. -/
example : ¬ ((1 + (1 : ℝ) * 1 / (1 * 1)) * (1 + Real.log (1 + (1 : ℝ) * 1 / (1 * 1))) <
    1 + (1 : ℝ) * 1 / (1 * 1) * (1 / 1) ^ 2) := by
  have h2 : (1 : ℝ) + 1 * 1 / (1 * 1) = 2 := by norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) * 1 / (1 * 1) * (1 / 1) ^ 2 = 1 := by norm_num
  rw [h2, h1, not_lt]
  linarith

/-- Non-vacuity of the characterization headline: at equal unit temperatures, unit prefactors
and unit incident power the joint maximum exists; it is at zero gap with `e^v ≤ 2`, or at a
positive gap obeying the band-gap balance. -/
example : ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
    ((g = 0 ∧ Real.exp v ≤ 2) ∨
      (0 < g ∧ planckPhotonSpectrum 1 g = planckPhotonSpectrum 1 g * (Real.exp v - 1))) := by
  obtain ⟨g, v, hg, hv, -, -, -, hBranch⟩ :=
    sq_global_efficiency_maximum_characterization 1 1 1 1 1
      one_pos one_pos one_pos one_pos one_pos
  refine ⟨g, v, hg, hv, ?_⟩
  rcases hBranch with ⟨h0, hw⟩ | ⟨hpos, hbal⟩
  · left
    refine ⟨h0, ?_⟩
    have h1 : (1 : ℝ) * 1 / (1 * 1) = 1 := by norm_num
    rw [h1] at hw
    linarith
  · right
    exact ⟨hpos, by simpa only [one_mul] using hbal⟩
