import CoelestisStatements.Spectroscopy.HarmonicReferenceKickVariance

/-! The nonzero q=1 kick from the first excited native oscillator level. -/

set_option autoImplicit false

noncomputable section

open QuantumMechanics.OneDimension Constants

namespace Coelestis.Spectroscopy

private def testOscillator : HarmonicOscillator where
  m := 1
  hm := by norm_num
  ω := 1
  hω := by norm_num

/-- The first excited state at unit mass, frequency and wave number has
central moment 3ℏ³/2. The level-0 line is included in the sum. -/
example : HasSum (fun k => (testOscillator.eigenValue k - testOscillator.eigenValue 1 -
    (ℏ : ℝ) ^ 2 / 2) ^ 2 * harmonicReferenceKickProbability testOscillator 1 1 k)
      (3 * (ℏ : ℝ) ^ 3 / 2) := by
  have h := harmonic_reference_kick_variance testOscillator 1 1
  have hEnergy : testOscillator.eigenValue 1 = (3 : ℝ) * ℏ / 2 := by
    norm_num [HarmonicOscillator.eigenValue, testOscillator]
    <;> ring
  rw [hEnergy] at h ⊢
  have hMass : testOscillator.m = 1 := rfl
  simpa only [hMass, pow_one, one_pow, mul_one, div_one,
    show (ℏ : ℝ) ^ 2 * (3 * ℏ / 2) = 3 * (ℏ : ℝ) ^ 3 / 2 by ring] using h

end Coelestis.Spectroscopy
