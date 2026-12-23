import Coelestis.Thermodynamics.HildebrandSolubility

/-! Tests for the Hildebrand solubility-parameter module (TH-12 extension). -/

set_option autoImplicit false

namespace Coelestis.Thermodynamics.HildebrandSolubilityTest

open Coelestis.Thermodynamics

/-- Known answer: cohesive energy density `10 / 2 = 5`. -/
example : cohesiveEnergyDensity 10 2 = 5 := by
  unfold cohesiveEnergyDensity
  norm_num

/-- Known answer: `δ = √4 = 2`. -/
private theorem solubilityParameter_four : solubilityParameter 4 = 2 := by
  unfold solubilityParameter
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: `δ = √1 = 1`. -/
private theorem solubilityParameter_one : solubilityParameter 1 = 1 := by
  unfold solubilityParameter
  exact Real.sqrt_one

/-- Known answer straight from the definitions: an equimolar-volume mixture with
`c₁₁ = 4`, `c₂₂ = 1`, `c₁₂ = 2` has `ΔU_mix = 5/2 - 9/4 = 1/4` per unit volume. -/
example : mixingEnergy 1 (1 / 2) (1 / 2) 4 1 2 = 1 / 4 := by
  unfold mixingEnergy pureCohesiveEnergy mixtureCohesiveEnergy
  norm_num

/-- Non-vacuity witness: all hypotheses of the equality criterion hold together, and with
`δ₁ = 2 ≠ 1 = δ₂` the mixing energy is strictly positive, equal to `(2 - 1)² / 4`. -/
example : mixingEnergy 1 (1 / 2) (1 / 2) 4 1 (geometricMeanCross 4 1) = 1 / 4 := by
  rw [hildebrand_mixingEnergy 1 (1 / 2) (1 / 2) 4 1 (by norm_num) (by norm_num) (by norm_num),
    solubilityParameter_four, solubilityParameter_one]
  norm_num

/-- Equal cohesive energy densities give zero mixing energy. -/
example : mixingEnergy 2 (1 / 3) (2 / 3) 9 9 (geometricMeanCross 9 9) = 0 :=
  (hildebrand_mixingEnergy_eq_zero_iff 2 (1 / 3) (2 / 3) 9 9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr rfl

end Coelestis.Thermodynamics.HildebrandSolubilityTest
