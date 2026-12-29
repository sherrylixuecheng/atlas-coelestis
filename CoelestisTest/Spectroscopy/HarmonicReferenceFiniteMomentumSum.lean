import CoelestisStatements.Spectroscopy.HarmonicReferenceFiniteMomentumSum

/-! An actual nonzero downward spectral line and a signed excited-state recoil sum. -/

set_option autoImplicit false

noncomputable section

open QuantumMechanics.OneDimension Constants MeasureTheory

namespace Coelestis.Spectroscopy

private def testOscillator : HarmonicOscillator where
  m := 1
  hm := by norm_num
  ω := 1
  hω := by norm_num

private def testWaveNumber : ℝ := Real.sqrt 2 / testOscillator.ξ

/-- The kick qξ=√2 gives a downward transition from reference 1 to 0 with weight e⁻¹
and a negative contribution to the signed first energy moment. -/
example : harmonicReferenceKickProbability testOscillator testWaveNumber 1 0 = Real.exp (-1) ∧
    (testOscillator.eigenValue 0 - testOscillator.eigenValue 1) *
      harmonicReferenceKickProbability testOscillator testWaveNumber 1 0 < 0 := by
  have hSame :
      harmonicReferenceKickFormFactor testOscillator testWaveNumber 1 0 =
        harmonicKickFormFactor testOscillator testWaveNumber 1 := by
    unfold harmonicReferenceKickFormFactor harmonicKickFormFactor harmonicKickWavefunction
    apply integral_congr_ae
    filter_upwards with x
    rw [testOscillator.eigenfunction_conj, testOscillator.eigenfunction_conj]
    ring
  have hScaled : harmonicKickScale testOscillator testWaveNumber = 1 := by
    rw [harmonicKickScale, testWaveNumber, div_mul_cancel₀ _ testOscillator.ξ_pos.ne',
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hWeight : harmonicReferenceKickProbability testOscillator testWaveNumber 1 0 =
      Real.exp (-1) := by
    unfold harmonicReferenceKickProbability
    rw [hSame]
    change harmonicKickProbability testOscillator testWaveNumber 1 = _
    rw [(harmonic_kick_response_f_sum testOscillator testWaveNumber).1, hScaled]
    norm_num
  refine ⟨hWeight, ?_⟩
  rw [hWeight]
  exact mul_neg_of_neg_of_pos (by
    have hℏ : 0 < (ℏ : ℝ) := ℏ_pos
    norm_num [HarmonicOscillator.eigenValue, testOscillator] <;> linarith) (Real.exp_pos _)

/-- At wave number one, reference level 2 has total weight one and the free recoil first moment
with the native physical ℏ. -/
example : HasSum (harmonicReferenceKickProbability testOscillator 1 2) 1 ∧
    HasSum (fun k => (testOscillator.eigenValue k - testOscillator.eigenValue 2) *
      harmonicReferenceKickProbability testOscillator 1 2 k) ((ℏ : ℝ) ^ 2 / 2) := by
  simpa [testOscillator] using harmonic_reference_kick_spectral_f_sum testOscillator 1 2

end Coelestis.Spectroscopy
