import Coelestis.Plasma.IonAcoustic

/-!
# PL-40 · Ion-acoustic dispersion checks

With all physical constants equal to one, `c_s² = λ_D² = ω_pi² = 1`, so at `k = 1` the
squared frequency is `1/2`. A direct witness checks the four amplitude equations at
`k = 1`, `ω = 0` is excluded, and the definitions are evaluated on known values.
-/

namespace Coelestis.Plasma.Test

/-- Known answers for the definitions at unit constants. -/
example : ionSoundSpeedSq 1 1 1 = 1 ∧ electronDebyeLengthSq 1 1 1 1 1 = 1 ∧
    plasmaFreqSq 1 1 1 1 = 1 ∧ ionAcousticFreqSq 1 1 1 = 1 / 2 := by
  norm_num [ionSoundSpeedSq, electronDebyeLengthSq, plasmaFreqSq, ionAcousticFreqSq]

/-- Known answer with distinct values: `c_s² = 4`, `λ_D² = 1/4`, `k = 2` give `ω² = 8`. -/
example : ionAcousticFreqSq 4 (1 / 4) 2 = 8 := by
  norm_num [ionAcousticFreqSq]

/-- The hypotheses hold together: a direct nonzero mode at unit constants and `k = 1`,
with `ω² = 1/2` realised by the amplitudes `N = 2`, `U = 2ω`, `Φ = 1`, `Nₑ = 1`. -/
example (ω : ℝ) (hω : ω ^ 2 = 1 / 2) :
    (2 : ℂ) ≠ 0 ∧ IonAcousticMode 1 1 1 1 1 1 1 ω 2 (2 * (ω : ℂ)) 1 1 := by
  have hωC : (ω : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hω]; norm_num
  refine ⟨two_ne_zero, ?_, ?_, ?_, ?_⟩
  · push_cast <;> ring
  · push_cast <;> linear_combination 2 * hωC
  · push_cast <;> ring
  · push_cast <;> ring

/-- Through the main theorem: at unit constants and `k = 1`, a mode exists at `ω = √(1/2)`. -/
example : ∃ N U Φ Nₑ : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ Φ ≠ 0 ∨ Nₑ ≠ 0) ∧
    IonAcousticMode 1 1 1 1 1 1 1 (Real.sqrt (1 / 2)) N U Φ Nₑ := by
  rw [ion_acoustic_dispersion _ _ _ _ _ _ _ _ one_pos one_pos one_pos one_pos one_pos one_pos
    one_ne_zero]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num [ionAcousticFreqSq, ionSoundSpeedSq, electronDebyeLengthSq]

/-- No ion-acoustic mode at zero frequency for `k = 1`. -/
example : ¬ ∃ N U Φ Nₑ : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ Φ ≠ 0 ∨ Nₑ ≠ 0) ∧
    IonAcousticMode 1 1 1 1 1 1 1 0 N U Φ Nₑ := by
  rw [ion_acoustic_dispersion _ _ _ _ _ _ _ _ one_pos one_pos one_pos one_pos one_pos one_pos
    one_ne_zero]
  norm_num [ionAcousticFreqSq, ionSoundSpeedSq, electronDebyeLengthSq]

end Coelestis.Plasma.Test
