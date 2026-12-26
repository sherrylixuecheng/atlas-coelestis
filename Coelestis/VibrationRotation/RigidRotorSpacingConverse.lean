import ChemPaperLib.SpectroscopyAndPhotochemistry.RotationalSpectrum
import Mathlib.Tactic

/-!
# What equal line spacing determines about rotor levels (VR-05)

Theory: the rigid-rotor term formula `B J (J + 1)` gives lines with constant spacing `2B`.
Conversely constant second difference `2B` fixes the levels only up to a linear function of `J`;
the zero of energy and the position of the first line remove that freedom.
Assumptions: real level energies indexed by natural numbers `J`.
Results: the general solution, uniqueness of the rigid rotor under the two extra data, and the
planar rotor `B J²` as a counterexample when the first-line condition is dropped.
Proof sketch: two-step induction on `J`.
Not covered: derivation of the levels from the angular Laplacian, centrifugal distortion.
Catalogue id: VR-05. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

open ChemPaperLib.SpectroscopyAndPhotochemistry

/-- Constant line spacing `2B` determines the levels up to a linear function. -/
theorem levels_of_equal_line_spacing {E : ℕ → ℝ} {B : ℝ}
    (hSpacing : ∀ J, (E (J + 2) - E (J + 1)) - (E (J + 1) - E J) = 2 * B) (J : ℕ) :
    E J = E 0 + (E 1 - E 0 - 2 * B) * J + RotationalSpectrum.energy B J := by
  have hPair : ∀ n : ℕ,
      E n = E 0 + (E 1 - E 0 - 2 * B) * n + B * ((n : ℝ) * (n + 1)) ∧
        E (n + 1) = E 0 + (E 1 - E 0 - 2 * B) * ((n : ℝ) + 1) +
          B * (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp
      · simp only [Nat.cast_zero, zero_add]
        ring
    | succ n ih =>
      obtain ⟨hn, hn₁⟩ := ih
      constructor
      · push_cast
        exact hn₁
      · have h := hSpacing n
        show E (n + 2) = _
        push_cast
        linear_combination h + 2 * hn₁ - hn
  unfold RotationalSpectrum.energy
  exact (hPair J).1

/-- With zero ground energy and first line `2B`, equal spacing gives exactly `B J (J + 1)`. -/
theorem rigid_rotor_levels_iff {E : ℕ → ℝ} {B : ℝ} :
    (E 0 = 0 ∧ E 1 - E 0 = 2 * B ∧
        ∀ J, (E (J + 2) - E (J + 1)) - (E (J + 1) - E J) = 2 * B) ↔
      ∀ J : ℕ, E J = RotationalSpectrum.energy B J := by
  constructor
  · rintro ⟨hZero, hFirst, hSpacing⟩ J
    rw [levels_of_equal_line_spacing hSpacing J, hZero]
    rw [hZero] at hFirst
    linear_combination (J : ℝ) * hFirst
  · intro hLevels
    refine ⟨?_, ?_, fun J => ?_⟩
    · rw [hLevels 0]
      simp [RotationalSpectrum.energy]
    · rw [hLevels 1, hLevels 0]
      simp only [RotationalSpectrum.energy, Nat.cast_zero, Nat.cast_one]
      ring
    · rw [hLevels (J + 2), hLevels (J + 1), hLevels J]
      simp only [RotationalSpectrum.energy]
      push_cast
      ring

/-- Counterexample: the planar rotor `J²` has zero ground energy and constant line spacing `2`,
but its levels are not those of the rigid rotor with `B = 1`. -/
theorem equal_spacing_does_not_give_rigid_rotor :
    ∃ E : ℕ → ℝ, E 0 = 0 ∧
      (∀ J, (E (J + 2) - E (J + 1)) - (E (J + 1) - E J) = 2 * 1) ∧
      ¬ ∀ J : ℕ, E J = RotationalSpectrum.energy 1 J := by
  refine ⟨fun J => (J : ℝ) ^ 2, by norm_num, fun J => ?_, fun h => ?_⟩
  · push_cast
    ring
  · have hOne := h 1
    norm_num [RotationalSpectrum.energy] at hOne

end Coelestis.VibrationRotation
