import Coelestis.Intermolecular.BornSolvation

/-! # Tests for the Born solvation energy (IM-07) -/

open Real Coelestis.Intermolecular

/-- The hypotheses can hold together with a charged ion in a polar medium, and then
solvation is favourable (`ε = 80`, roughly water). -/
example : bornSolvationEnergy 1 1 80 1 < 0 :=
  (bornSolvationEnergy_neg_iff 1 one_pos (by norm_num) one_pos).2 ⟨by norm_num, one_ne_zero⟩

/-- Known answer: a unit charge on a unit sphere with `ε₀ = 1` has vacuum self-energy
`1/(8π)`, and in a medium with `ε = 2` the solvation energy is `−1/(16π)`. -/
example : bornSelfEnergy 1 1 1 1 = 1 / (8 * π) := by
  rw [bornSelfEnergy_eq 1 one_pos le_rfl one_pos]; ring

example : bornSolvationEnergy 1 1 2 1 = -(1 / (16 * π)) := by
  rw [bornSolvationEnergy_eq 1 one_pos (by norm_num) one_pos]
  have := pi_pos
  field_simp
  ring

/-- Vacuum (`ε = 1`) gives no solvation energy. -/
example (q : ℝ) : bornSolvationEnergy q 1 1 1 = 0 := by
  simp [bornSolvationEnergy]

/-- The integrand at `r = 2` for `q = ε₀ = ε = 1` is `1/(32π)`
(energy density `1/(512π²)` times area `16π`). -/
example : bornFieldEnergyDensity 1 1 1 2 = 1 / (32 * π) := by
  simp only [bornFieldEnergyDensity, Stoodfast.Physics.EM.coulombField]
  have := pi_pos
  field_simp
  ring
