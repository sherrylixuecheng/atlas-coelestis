import Coelestis.SoftMatter.OnsagerGainSeparation

/-!
# PS-89 · Tests for gain separation and compact threshold attainment

In a three-state model the isotropic state has zero entropy and gain. A
nearby state has insufficient gain to win at the comparison coupling. A
separated state wins there and ties isotropy at coupling one half, with
gain two. The exact threshold follows from the compact-sublevel theorem.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter.OnsagerGainSeparationTest

private def entropy : Fin 3 → ℝ := ![0, 1, 1]
private noncomputable def gain : Fin 3 → ℝ := ![0, 1 / 4, 2]
private noncomputable def deviation : Fin 3 → ℝ := ![0, 1 / 2, 2]

private theorem square_bound (x : Fin 3) : deviation x ^ 2 ≤ 4 * entropy x := by
  fin_cases x <;> norm_num [deviation, entropy, Matrix.cons_val_two]

private theorem local_stability (x : Fin 3) (hx : deviation x ≤ 1) : gain x ≤ entropy x := by
  fin_cases x <;> norm_num [deviation, Matrix.cons_val_two] at hx
  all_goals norm_num [entropy, gain]

example : (1 : ℝ) < deviation 2 ∧ (1 / 4 : ℝ) < gain 2 := by
  simpa using onsager_gain_floor_of_local_stability entropy gain deviation 1 1 one_pos one_pos
    square_bound (by simpa using local_stability) 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num [entropy, gain, Matrix.cons_val_two])

example :
    ∃ (threshold : ℝ) (x : Fin 3), threshold = 1 / 2 ∧ x = 2 ∧
      (1 : ℝ) / 4 < gain x ∧ entropy x - threshold * gain x = 0 ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ y, 0 ≤ entropy y - c * gain y) ↔ c ≤ threshold) := by
  obtain ⟨t, x, _, _, hDist, hGain, hTie, hThreshold⟩ :=
    onsager_coexistence_from_local_gain_separation entropy gain deviation 1 1 one_pos one_pos
      square_bound (by simpa using local_stability)
      ⟨2, by norm_num [entropy, gain, Matrix.cons_val_two]⟩ (Set.toFinite _).isCompact
      (continuous_of_discreteTopology.lowerSemicontinuous.lowerSemicontinuousOn _)
  have hx : x = 2 := by
    fin_cases x <;> norm_num [deviation, Matrix.cons_val_two] at hDist
    rfl
  have ht : t = 1 / 2 := by
    rw [hx] at hTie
    norm_num [entropy, gain, Matrix.cons_val_two] at hTie
    linarith only [hTie]
  exact ⟨t, x, ht, hx, by simpa using hGain, hTie, hThreshold⟩

end Coelestis.SoftMatter.OnsagerGainSeparationTest
