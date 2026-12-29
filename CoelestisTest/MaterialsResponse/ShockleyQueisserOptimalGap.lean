import Coelestis.MaterialsResponse.ShockleyQueisserOptimalGap

/-! Tests for MR-15, envelope theorem and optimal band gap of the detailed-balance curve. -/

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

/-- Known answer: for a source twice as hot as the cell, unit prefactors and the voltage
`v = log (1 + (e − 1)/(e^{1/2} − 1))`, the gap `g = 1` satisfies the band-gap balance
(`n(2, 1) = 1/(e^{1/2} − 1)`, `n(1, 1) = 1/(e − 1)`), and by uniqueness it is the only positive
gap that does. -/
example (b : ℝ) (hb : 0 < b)
    (hBalance : (1 : ℝ) * planckPhotonSpectrum 2 b = 1 * planckPhotonSpectrum 1 b *
      (Real.exp (Real.log (1 + (Real.exp 1 - 1) / (Real.exp (1 / 2) - 1))) - 1)) :
    b = 1 := by
  have hh : 0 < Real.exp (1 / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hq : 0 < 1 + (Real.exp 1 - 1) / (Real.exp (1 / 2) - 1) := by positivity
  have hv : 0 < Real.log (1 + (Real.exp 1 - 1) / (Real.exp (1 / 2) - 1)) :=
    Real.log_pos (by linarith [div_pos he hh])
  have hOne : (1 : ℝ) * planckPhotonSpectrum 2 1 = 1 * planckPhotonSpectrum 1 1 *
      (Real.exp (Real.log (1 + (Real.exp 1 - 1) / (Real.exp (1 / 2) - 1))) - 1) := by
    rw [Real.exp_log hq]
    unfold planckPhotonSpectrum
    rw [div_one]
    field_simp
    ring
  exact sq_gap_balance_unique 2 1 1 1 _ b 1 two_pos one_pos one_pos one_pos (by norm_num) hv hb
    one_pos hBalance hOne

/-- Non-vacuity of the envelope theorem: at gap `1`, source twice as hot as the cell and unit
prefactors, a maximum-power voltage exists and the optimal-voltage power is differentiable
there with the fixed-voltage partial derivative. -/
example : ∃ v : ℝ, 0 < v ∧
    sqOptimalPower 2 1 1 1 1 = sqPower 2 1 1 1 1 v ∧
    HasDerivAt (sqOptimalPower 2 1 1 1)
      (v * (-1 * planckPhotonSpectrum 2 1 + 1 * planckPhotonSpectrum 1 1 * (Real.exp v - 1))) 1 := by
  have hG : 0 < (1 : ℝ) * sqPhotonTail 2 1 :=
    mul_pos one_pos ((sq_tail_properties two_pos).2.2 1 zero_le_one)
  have hD : 0 < (1 : ℝ) * sqPhotonTail 1 1 :=
    mul_pos one_pos ((sq_tail_properties one_pos).2.2 1 zero_le_one)
  obtain ⟨v, hv, -, hStat, -⟩ := radiative_diode_optimum _ _ hG hD
  exact ⟨v, hv, sqOptimalPower_hasDerivAt_gap 2 1 1 1 1 v two_pos one_pos one_pos one_pos
    one_pos hv.le hStat⟩

/-- Non-vacuity of the characterization headline: for a source twice as hot as the cell, unit
prefactors and unit incident power, the optimal-voltage efficiency curve attains its maximum over
all gaps, at a gap `g` that is zero with `e^v ≤ 3` or positive with a vanishing derivative. -/
example : ∃ g v : ℝ, 0 ≤ g ∧
    (∀ b : ℝ, 0 ≤ b → sqOptimalPower 2 1 1 1 b / 1 ≤ sqOptimalPower 2 1 1 1 g / 1) ∧
    ((g = 0 ∧ Real.exp v ≤ 3) ∨
      (0 < g ∧ HasDerivAt (fun b => sqOptimalPower 2 1 1 1 b / 1) 0 g)) := by
  obtain ⟨g, v, hg, -, -, -, hMax, hBranch⟩ :=
    sq_optimal_gap_characterization 2 1 1 1 1 two_pos one_pos one_pos one_pos one_pos
  refine ⟨g, v, hg, hMax, ?_⟩
  rcases hBranch with ⟨h0, hw⟩ | ⟨hpos, hd, -⟩
  · left
    refine ⟨h0, ?_⟩
    have h2 : (1 : ℝ) * 2 / (1 * 1) = 2 := by norm_num
    rw [h2] at hw
    linarith
  · exact Or.inr ⟨hpos, hd⟩

/-- Known answer: at equal temperatures and unit prefactors the gap discriminant is the constant
`2 − 2(1 + log 2) = −2 log 2` at every positive gap. -/
example (b : ℝ) (hb : 0 < b) : sqGapDiscriminant 1 1 1 1 b = -2 * Real.log 2 := by
  have hN : 0 < sqPhotonTail 1 b := (sq_tail_properties one_pos).2.2 b hb.le
  have hn : 0 < planckPhotonSpectrum 1 b := by
    unfold planckPhotonSpectrum
    have hd : 0 < Real.exp (b / 1) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by simpa using hb))
    positivity
  have hρ : sqSpectralRatio 1 1 1 1 b = 1 := by
    unfold sqSpectralRatio; rw [one_mul, div_self hn.ne']
  have hQ : (1 : ℝ) * sqPhotonTail 1 b / (1 * sqPhotonTail 1 b) = 1 := by
    rw [one_mul, div_self hN.ne']
  rw [sqGapDiscriminant, hρ, hQ]
  norm_num
  ring

/-- Non-vacuity of the transversality hypothesis: at equal temperatures and unit prefactors the
discriminant has no positive zero, so the hypothesis of `sq_optimal_gap_unique_of_transversal`
holds, and that theorem yields a unique optimal gap. -/
example : ∃! g : ℝ, 0 ≤ g ∧ ∀ b : ℝ, 0 ≤ b →
    sqOptimalPower 1 1 1 1 b / 1 ≤ sqOptimalPower 1 1 1 1 g / 1 := by
  refine sq_optimal_gap_unique_of_transversal 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos ?_
  intro b hb h0
  exfalso
  have hN : 0 < sqPhotonTail 1 b := (sq_tail_properties one_pos).2.2 b hb.le
  have hn : 0 < planckPhotonSpectrum 1 b := by
    unfold planckPhotonSpectrum
    have hd : 0 < Real.exp (b / 1) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by simpa using hb))
    positivity
  have hρ : sqSpectralRatio 1 1 1 1 b = 1 := by
    unfold sqSpectralRatio; rw [one_mul, div_self hn.ne']
  have hQ : (1 : ℝ) * sqPhotonTail 1 b / (1 * sqPhotonTail 1 b) = 1 := by
    rw [one_mul, div_self hN.ne']
  rw [sqGapDiscriminant, hρ, hQ] at h0
  have hl : 0 < Real.log (1 + 1 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- Equal temperatures: every positive gap is strictly worse than zero gap. -/
example : sqOptimalPower 1 1 1 1 1 / 1 < sqOptimalPower 1 1 1 1 0 / 1 :=
  (sq_optimal_gap_unique_equal_temperatures 1 1 1 1 one_pos one_pos one_pos one_pos).2 1 one_pos

end Coelestis.MaterialsResponse
