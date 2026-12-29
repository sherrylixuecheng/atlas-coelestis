import CoelestisStatements.Spectroscopy.HarmonicThermalMomentumResponse

/-! Known-answer Gibbs occupations and nonzero upward and downward thermal density lines. -/

set_option autoImplicit false

noncomputable section

open QuantumMechanics.OneDimension Constants MeasureTheory
open scoped ENNReal

namespace Coelestis.Spectroscopy

private def testOscillator : HarmonicOscillator where
  m := 1
  hm := by norm_num
  ω := 1
  hω := by norm_num

private def testβ : ℝ := Real.log 2 / ((ℏ : ℝ) * testOscillator.ω)

private theorem testβ_pos : 0 < testβ :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos ℏ_pos testOscillator.hω)

private def testWave : ℝ := Real.sqrt 2 / testOscillator.ξ

/-- At r=1/2 and qξ=√2 the pair 0↔1 contributes unequal positive line masses.
Each contribution gives a strictly positive atom in the full thermal measure. -/
example :
    harmonicThermalKickWeight testOscillator testβ testWave 0 1 = Real.exp (-1) / 2 ∧
    harmonicThermalKickWeight testOscillator testβ testWave 1 0 = Real.exp (-1) / 4 ∧
    0 < harmonicThermalDensityResponse testOscillator testβ testWave
      {testOscillator.eigenValue 1 - testOscillator.eigenValue 0} ∧
    0 < harmonicThermalDensityResponse testOscillator testβ testWave
      {testOscillator.eigenValue 0 - testOscillator.eigenValue 1} := by
  have hΩ : 0 < ((ℏ : ℝ) * testOscillator.ω) := mul_pos ℏ_pos testOscillator.hω
  have hRatio : Real.exp (-testβ * ((ℏ : ℝ) * testOscillator.ω)) = (1 / 2 : ℝ) := by
    unfold testβ
    rw [neg_mul, div_mul_cancel₀ _ hΩ.ne', Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hGibbs := (harmonic_thermal_gibbs_weights testOscillator testβ testβ_pos).2.1
  have hOcc₀ := hGibbs 0
  have hOcc₁ := hGibbs 1
  rw [hRatio] at hOcc₀ hOcc₁
  norm_num at hOcc₀ hOcc₁
  have hScale : harmonicKickScale testOscillator testWave = 1 := by
    rw [harmonicKickScale, testWave, div_mul_cancel₀ _ testOscillator.ξ_pos.ne',
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hUp : harmonicReferenceKickProbability testOscillator testWave 0 1 = Real.exp (-1) := by
    change harmonicKickProbability testOscillator testWave 1 = _
    rw [(harmonic_kick_response_f_sum testOscillator testWave).1, hScale]
    norm_num
  have hDown : harmonicReferenceKickProbability testOscillator testWave 1 0 = Real.exp (-1) := by
    unfold harmonicReferenceKickProbability at hUp ⊢
    rw [harmonic_thermal_kick_reversal testOscillator testWave 1 0]
    exact hUp
  have hWUp : harmonicThermalKickWeight testOscillator testβ testWave 0 1 = Real.exp (-1) / 2 := by
    rw [harmonicThermalKickWeight, hOcc₀, hUp]
    ring
  have hWDown : harmonicThermalKickWeight testOscillator testβ testWave 1 0 = Real.exp (-1) / 4 := by
    rw [harmonicThermalKickWeight, hOcc₁, hDown]
    ring
  have hAtom (n k : ℕ) (h : 0 < harmonicThermalKickWeight testOscillator testβ testWave n k) :
      0 < harmonicThermalDensityResponse testOscillator testβ testWave
        {testOscillator.eigenValue k - testOscillator.eigenValue n} := by
    let F (p : ℕ × ℕ) : Measure ℝ :=
      ENNReal.ofReal (harmonicThermalKickWeight testOscillator testβ testWave p.1 p.2) •
        Measure.dirac (testOscillator.eigenValue p.2 - testOscillator.eigenValue p.1)
    have hSingle := Measure.le_iff.mp (Measure.le_sum F (n, k))
      {testOscillator.eigenValue k - testOscillator.eigenValue n} (measurableSet_singleton _)
    have hPos : 0 < F (n, k) {testOscillator.eigenValue k - testOscillator.eigenValue n} := by
      simpa [F] using ENNReal.ofReal_pos.mpr h
    exact hPos.trans_le hSingle
  refine ⟨hWUp, hWDown, hAtom 0 1 ?_, hAtom 1 0 ?_⟩
  · rw [hWUp]
    exact div_pos (Real.exp_pos _) (by norm_num)
  · rw [hWDown]
    exact div_pos (Real.exp_pos _) (by norm_num)

/-- A Gibbs mixture at the same positive temperature has precisely unit elastic mass at q=0. -/
example : harmonicThermalDensityResponse testOscillator testβ 0 = Measure.dirac (0 : ℝ) :=
  harmonic_thermal_density_zero_wave testOscillator testβ testβ_pos

end Coelestis.Spectroscopy
