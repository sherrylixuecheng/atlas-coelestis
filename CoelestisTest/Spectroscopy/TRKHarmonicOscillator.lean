import CoelestisStatements.Spectroscopy.TRKHarmonicOscillator

/-! Known signed strengths in an anisotropic oscillator and the zero-lowering endpoint. -/

set_option autoImplicit false

noncomputable section

open QuantumMechanics

namespace Coelestis.Spectroscopy

private def testOscillator : HarmonicOscillator 2 where
  m := 1
  hm := by norm_num
  ω i := if i = 0 then 1 else 2
  hω i := by split <;> norm_num

private def testExcited (i : Fin 2) : ℕ := if i = 0 then 2 else 3

/-- The excited state (2,3) gives +3,−2 along the first axis and +4,−3 along the second. -/
example :
    harmonicTRKStrength testOscillator 0 testExcited (harmonicTRKUp 0 testExcited) = 3 ∧
    harmonicTRKStrength testOscillator 0 testExcited (harmonicTRKDown 0 testExcited) = -2 ∧
    harmonicTRKStrength testOscillator 1 testExcited (harmonicTRKUp 1 testExcited) = 4 ∧
    harmonicTRKStrength testOscillator 1 testExcited (harmonicTRKDown 1 testExcited) = -3 := by
  have h0 := harmonic_trk_signed_strengths testOscillator 0 testExcited
  have h1 := harmonic_trk_signed_strengths testOscillator 1 testExcited
  exact ⟨by simpa [testExcited, show (2 : ℝ) + 1 = 3 by norm_num] using h0.1,
    by simpa [testExcited] using h0.2.1,
    by simpa [testExcited, show (3 : ℝ) + 1 = 4 by norm_num] using h1.1,
    by simpa [testExcited] using h1.2.1⟩

/-- With zero quanta along an axis the lowering amplitude vanishes, even when
the other coordinate is excited. The upward strength is one. -/
example :
    let n : Fin 2 → ℕ := fun i => if i = 0 then 0 else 2
    inner ℂ (testOscillator.eigenstate (harmonicTRKDown 0 n) : testOscillator.HS)
      (harmonicTRKPositionState testOscillator 0 n) = 0 ∧
    harmonicTRKStrength testOscillator 0 n (harmonicTRKUp 0 n) = 1 := by
  dsimp only
  let n : Fin 2 → ℕ := fun i => if i = 0 then 0 else 2
  have h := harmonic_trk_signed_strengths testOscillator 0 n
  exact ⟨h.2.2.2 (by simp [n]), by simpa [n] using h.1⟩

end Coelestis.Spectroscopy
