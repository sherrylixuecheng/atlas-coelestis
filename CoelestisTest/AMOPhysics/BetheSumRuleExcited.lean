import Coelestis.AMOPhysics.BetheSumRuleExcited

/-!
# Tests for AM-17 · Bethe's leading logarithm for any state

Three-level model: energies `0, 1, 4`, momentum matrix with `P₀₁ = P₁₂ = 1` (and Hermitian
partners), state `n = 1`, which is not a ground state: channel `0` has gap `−1` and weight `−1`,
channel `2` has gap `3` and weight `3`.
* Known answer: the signed sum `∑_m (E_m − E_1)|P_m1|² = −1 + 3 = 2`.
* Non-vacuity: with `M = c = ħ = α = Z = n = 1`, `a₀ = 1`, `ρ₀ = 1/π` and `Ry = 1/2`, the contact
  term `2π Z α ħ³ c ρ₀ = 2` matches, so every hypothesis of `bethe_leading_log_of_contact` holds
  for an excited state with a negative-gap channel.
-/

set_option autoImplicit false

namespace CoelestisTest.AMOPhysics.BetheSumRuleExcited

open Coelestis.AMOPhysics

/-- Energies of the three-level model. -/
noncomputable def threeLevelEnergy : Fin 3 → ℝ := ![0, 1, 4]

/-- Momentum matrix of the three-level model. -/
noncomputable def threeLevelMomentum : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

lemma threeLevelMomentum_hermitian : threeLevelMomentum.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [threeLevelMomentum]

/-- State `1` is not a ground state. -/
lemma threeLevel_not_ground : ¬ ∀ m, threeLevelEnergy 1 ≤ threeLevelEnergy m := by
  intro h
  have := h 0
  norm_num [threeLevelEnergy] at this

/-- Known answer: the signed sum rule at state `1` gives `−1 + 3 = 2`. -/
lemma threeLevel_half_double_commutator :
    (matrixCommutator threeLevelMomentum
      (matrixCommutator (energyMatrix threeLevelEnergy) threeLevelMomentum) 1 1).re / 2 = 2 := by
  rw [← double_commutator_sum_rule_re threeLevelEnergy threeLevelMomentum
    threeLevelMomentum_hermitian 1]
  simp [Fin.sum_univ_three, threeLevelEnergy, threeLevelMomentum]
  norm_num

/-- The contact input holds with unit constants and `ρ₀ = 1/π`. -/
lemma threeLevel_contact :
    (matrixCommutator threeLevelMomentum
      (matrixCommutator (energyMatrix threeLevelEnergy) threeLevelMomentum) 1 1).re / 2 =
      2 * Real.pi * 1 * 1 * 1 ^ 3 * 1 * (1 / Real.pi) := by
  rw [threeLevel_half_double_commutator]
  field_simp

/-- Non-vacuity: the signed weights of the excited state `1` sum to `4 α² Z⁴ Ry / n³ = 2`. -/
example :
    ∑ m : {m : Fin 3 // threeLevelEnergy m ≠ threeLevelEnergy 1},
      (threeLevelEnergy m - threeLevelEnergy 1) * Complex.normSq (threeLevelMomentum m 1) /
        (1 * 1) ^ 2 = 4 * 1 ^ 2 * 1 ^ 4 * (1 / 2) / 1 ^ 3 :=
  bethe_weight_sum_of_contact_signed threeLevelEnergy threeLevelMomentum
    threeLevelMomentum_hermitian 1 1 1 1 1 1 (1 / 2) 1 (1 / Real.pi) 1
    one_pos one_pos one_pos one_pos one_pos threeLevel_contact
    (by field_simp) (by norm_num) (by norm_num)

/-- Non-vacuity: every hypothesis of the excited-state leading-log theorem holds together. -/
example :=
  bethe_leading_log_of_contact threeLevelEnergy threeLevelMomentum
    threeLevelMomentum_hermitian 1 1 1 1 1000 1 1 (1 / 2) 1 (1 / Real.pi) 1
    one_pos one_pos one_pos one_pos one_pos (by norm_num) one_ne_zero threeLevel_contact
    (by field_simp) (by norm_num) (by norm_num)

/-- Known answer for the signed log-combination: gaps `−1, 3`, weights `−1, 3` (total `2`) give
`∑ w log(K/|g|) = 2 log K − 3 log 3`. -/
example (cutoff : ℝ) (hCutoff : 0 < cutoff) :
    (-1) * Real.log (cutoff / |(-1 : ℝ)|) + 3 * Real.log (cutoff / |(3 : ℝ)|) =
      2 * Real.log cutoff - 3 * Real.log 3 := by
  rw [Real.log_div hCutoff.ne' (by norm_num), Real.log_div hCutoff.ne' (by norm_num)]
  norm_num
  ring

end CoelestisTest.AMOPhysics.BetheSumRuleExcited
