import Coelestis.AMOPhysics.BetheSumRule

/-!
# Tests for AM-17 · the Bethe weighted sum from the double-commutator sum rule

Two-level model: energies `0, 2`, momentum matrix `[[0, 1], [1, 0]]`, ground state `0`.
* Known answer: `[P,[H,P]]₀₀ = 2 · (2 − 0) · 1 = 4`, so `Re/2 = 2`.
* Non-vacuity of the bridge: with `M = c = ħ = α = Z = n = 1`, `a₀ = 1`, `ρ₀ = 1/π` and
  `Ry = 1/2`, the contact term `2π Z α ħ³ c ρ₀ = 2` matches, every hypothesis of
  `bethe_s_state_leading_log_of_contact` holds, and the Bethe weights sum to `4 α² Z⁴ Ry/n³ = 2`.
-/

set_option autoImplicit false

namespace CoelestisTest.AMOPhysics.BetheSumRule

open Coelestis.AMOPhysics

/-- Energies of the two-level model. -/
noncomputable def twoLevelEnergy : Fin 2 → ℝ := ![0, 2]

/-- Momentum matrix of the two-level model. -/
noncomputable def twoLevelMomentum : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma twoLevelMomentum_hermitian : twoLevelMomentum.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [twoLevelMomentum]

lemma twoLevel_ground : ∀ m, twoLevelEnergy 0 ≤ twoLevelEnergy m := by
  intro m
  fin_cases m <;> norm_num [twoLevelEnergy]

/-- Known answer: the sum rule gives `∑_m (E_m − E_0)|P_m0|² = 2`. -/
lemma twoLevel_half_double_commutator :
    (matrixCommutator twoLevelMomentum
      (matrixCommutator (energyMatrix twoLevelEnergy) twoLevelMomentum) 0 0).re / 2 = 2 := by
  rw [← double_commutator_sum_rule_re twoLevelEnergy twoLevelMomentum
    twoLevelMomentum_hermitian 0]
  simp [Fin.sum_univ_two, twoLevelEnergy, twoLevelMomentum]

lemma twoLevel_contact :
    (matrixCommutator twoLevelMomentum
      (matrixCommutator (energyMatrix twoLevelEnergy) twoLevelMomentum) 0 0).re / 2 =
      2 * Real.pi * 1 * 1 * 1 ^ 3 * 1 * (1 / Real.pi) := by
  rw [twoLevel_half_double_commutator]
  field_simp

lemma twoLevel_weight_sum :
    ∑ m : {m : Fin 2 // twoLevelEnergy 0 < twoLevelEnergy m},
      (twoLevelEnergy m - twoLevelEnergy 0) * Complex.normSq (twoLevelMomentum m 0) / (1 * 1) ^ 2 =
      4 * 1 ^ 2 * 1 ^ 4 * (1 ^ 2 * 1 * 1 ^ 2 / 2) / 1 ^ 3 :=
  bethe_weight_sum_of_contact twoLevelEnergy twoLevelMomentum twoLevelMomentum_hermitian 0
    twoLevel_ground 1 1 1 1 1 (1 ^ 2 * 1 * 1 ^ 2 / 2) 1 (1 / Real.pi) 1
    one_pos one_pos one_pos one_pos one_pos twoLevel_contact
    (by field_simp) (by norm_num) rfl

/-- Non-vacuity of every hypothesis of the ground-state Bethe bridge (cutoff `1`). -/
example :
    let gap := fun m : {m : Fin 2 // twoLevelEnergy 0 < twoLevelEnergy m} =>
      twoLevelEnergy m - twoLevelEnergy 0
    let weight := fun m : {m : Fin 2 // twoLevelEnergy 0 < twoLevelEnergy m} =>
      (twoLevelEnergy m - twoLevelEnergy 0) * Complex.normSq (twoLevelMomentum m 0) / (1 * 1) ^ 2
    let effectiveGap := Real.exp ((∑ m, weight m * Real.log (gap m)) / (∑ m, weight m))
    2 * 1 / (3 * Real.pi) * (∑ m, weight m * Real.log (1 / gap m)) =
      (8 / (3 * Real.pi)) * 1 ^ 3 * 1 ^ 4 * (1 ^ 2 * 1 * 1 ^ 2 / 2) / 1 ^ 3 *
        Real.log (1 / effectiveGap) :=
  bethe_s_state_leading_log_of_contact twoLevelEnergy twoLevelMomentum
    twoLevelMomentum_hermitian 0 twoLevel_ground 1 1 1 1 1 1 (1 ^ 2 * 1 * 1 ^ 2 / 2) 1
    (1 / Real.pi) 1 one_pos one_pos one_pos one_pos one_pos one_pos
    (by rw [twoLevel_weight_sum]; norm_num) twoLevel_contact (by field_simp) (by norm_num) rfl

end CoelestisTest.AMOPhysics.BetheSumRule
