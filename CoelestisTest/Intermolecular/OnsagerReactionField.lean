import Coelestis.Intermolecular.OnsagerReactionField

/-! # Tests for the Onsager reaction field (IM-09) -/

open Real Coelestis.Intermolecular

/-- The hypotheses can hold together: with `μ = ε₀ = a = 1` and `ε = 2` the Onsager coefficients
satisfy both matching conditions at the cavity surface. -/
example :
    onsagerInnerRadial 1 1 (onsagerReactionCoeff 1 1 2 1) 1
        = onsagerOuterRadial (onsagerOuterCoeff 1 1 2) 1 ∧
      deriv (onsagerInnerRadial 1 1 (onsagerReactionCoeff 1 1 2 1)) 1
        = 2 * deriv (onsagerOuterRadial (onsagerOuterCoeff 1 1 2)) 1 :=
  (onsager_matching_iff 1 _ _ one_pos (by norm_num) one_pos).2 ⟨rfl, rfl⟩

/-- Known answer: `μ = ε₀ = a = 1`, `ε = 2` gives `R = 2/(20π) = 1/(10π)` and
`A = 3/(20π)`. -/
example : onsagerReactionCoeff 1 1 2 1 = 1 / (10 * π) := by
  simp only [onsagerReactionCoeff]
  have := pi_pos
  field_simp
  ring

example : onsagerOuterCoeff 1 1 2 = 3 / (20 * π) := by
  simp only [onsagerOuterCoeff]
  have := pi_pos
  field_simp
  ring

/-- Known answer: the reaction-field energy there is `−½ · 1/(10π) = −1/(20π)`. -/
example : reactionFieldEnergy 1 (onsagerReactionCoeff 1 1 2 1) = -(1 / (20 * π)) := by
  rw [reactionFieldEnergy_onsager 1 one_pos (by norm_num) one_pos]
  have := pi_pos
  field_simp
  ring

/-- In vacuum (`ε = 1`) there is no reaction field. -/
example (μ ε₀ a : ℝ) : onsagerReactionCoeff μ ε₀ 1 a = 0 := by
  simp [onsagerReactionCoeff]

/-- A unit dipole in a polar medium (`ε = 80`) has negative reaction-field energy. -/
example : reactionFieldEnergy 1 (onsagerReactionCoeff 1 1 80 1) < 0 :=
  (reactionFieldEnergy_onsager_neg_iff 1 one_pos (by norm_num) one_pos).2
    ⟨by norm_num, one_ne_zero⟩

/-- Known answer for the radial factors: `g_in(2) = 1/(16π) − 2` for `μ = ε₀ = R = 1`,
and `g_out(2) = 3/4` for `A = 3`. -/
example : onsagerInnerRadial 1 1 1 2 = 1 / (16 * π) - 2 := by
  simp only [onsagerInnerRadial]
  norm_num
  ring

example : onsagerOuterRadial 3 2 = 3 / 4 := by
  norm_num [onsagerOuterRadial]
