import CoelestisStatements.Spectroscopy.HarmonicFiniteMomentumResponse

/-! Exact nonzero-wave-number line weights, phase and first moment in the native oscillator. -/

set_option autoImplicit false

noncomputable section

open QuantumMechanics.OneDimension Constants

namespace Coelestis.Spectroscopy

private def testOscillator : HarmonicOscillator where
  m := 1
  hm := by norm_num
  ω := 1
  hω := by norm_num

private def testWaveNumber : ℝ := Real.sqrt 2 / testOscillator.ξ

private theorem test_wave_scaled : testWaveNumber * testOscillator.ξ = Real.sqrt 2 :=
  div_mul_cancel₀ _ testOscillator.ξ_pos.ne'

/-- A nonzero kick with qξ=√2 has Poisson mean one, so the physical elastic and
one-quantum lines both carry e⁻¹ and the two-quantum line carries e⁻¹/2. -/
example : 0 < testWaveNumber ∧
    harmonicKickProbability testOscillator testWaveNumber 0 = Real.exp (-1) ∧
    harmonicKickProbability testOscillator testWaveNumber 1 = Real.exp (-1) ∧
    harmonicKickProbability testOscillator testWaveNumber 2 = Real.exp (-1) / 2 := by
  have hScale : harmonicKickScale testOscillator testWaveNumber = 1 := by
    rw [harmonicKickScale, test_wave_scaled, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨div_pos (Real.sqrt_pos.2 (by norm_num)) testOscillator.ξ_pos, ?_⟩
  simp only [(harmonic_kick_response_f_sum testOscillator testWaveNumber).1, hScale]
  norm_num [Nat.factorial]

/-- The positive-phase sign is observable in the imaginary one-quantum amplitude. -/
example :
    harmonicKickFormFactor testOscillator testWaveNumber 1 =
      (Real.exp (-(1 / 2 : ℝ)) : ℂ) * Complex.I := by
  have hScale : harmonicKickScale testOscillator testWaveNumber = 1 := by
    rw [harmonicKickScale, test_wave_scaled, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [harmonic_kick_form_factor, hScale, test_wave_scaled]
  norm_num <;> field_simp [hS] <;> ring

/-- With no kick, all probability remains in the elastic line. -/
example : harmonicKickProbability testOscillator 0 0 = 1 ∧
    harmonicKickProbability testOscillator 0 1 = 0 := by
  simp [(harmonic_kick_response_f_sum testOscillator 0).1, harmonicKickScale]

end Coelestis.Spectroscopy
