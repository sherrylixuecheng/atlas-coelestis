import Coelestis.Inorganic.PentagonalBipyramidSkeletalModel

/-!
# Tests for the pentagonal-bipyramid skeletal model (IC-09)

Known answers for `t`, the geometry (the ring is the regular pentagon:
`cos 72° = (√5 - 1)/4`, checked against `Real.cos`) and the matrix elements, and a non-vacuity
witness at `βr = -1`, `σ = 1`, `π = -1`, `γ = 1` (`βr π = 1 < 6 γ²`), where `B₇H₇²⁻` and
`C₂B₅H₇` fill exactly the eight bonding levels.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic QuadraticAlgebra

/-- `t² = (5 + √5)/2`. -/
theorem goldenT_sq : goldenT ^ 2 = (5 + Real.sqrt 5) / 2 := by
  rw [sq, goldenT_mul_self, sqrt5Hom_apply]
  simp [goldenNormSq]
  ring

/-- The second ring vertex has `x = cos 72° = cos (2π/5)`. -/
example : pbpPos 3 0 = Real.cos (2 * Real.pi / 5) := by
  have hX : pbpPosT 3 0 = pc1 := rfl
  have hCos : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  rw [pbpPos, hX, hCos, Real.cos_pi_div_five, sqrt5Hom_apply]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp [pbpWeight, pc1]
  linear_combination (-1 / 8 : ℝ) * h5

/-- The second ring vertex lies on the unit circle (`y = t/2 = sin 72°`). -/
example : pbpPos 3 0 ^ 2 + pbpPos 3 1 ^ 2 = 1 := by
  have hX : pbpPosT 3 0 = pc1 := rfl
  have hY : pbpPosT 3 1 = 1 / 2 := rfl
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [pbpPos, pbpPos, hX, hY, sqrt5Hom_apply]
  simp [pbpWeight, pc1, map_ofNat]
  linear_combination (1 / 4 : ℝ) * goldenT_sq + (1 / 16 : ℝ) * h5

/-- The two apices do not interact. -/
example (βr σ π γ : ℝ) : pentagonalBipyramidHamiltonian βr σ π γ (0, 0) (1, 0) = 0 := by
  simp [pentagonalBipyramidHamiltonian, cageMatrix, pbpAdj]

/-- Non-adjacent ring vertices do not interact. -/
example (βr σ π γ : ℝ) : pentagonalBipyramidHamiltonian βr σ π γ (2, 0) (4, 0) = 0 := by
  simp [pentagonalBipyramidHamiltonian, cageMatrix, pbpAdj]

/-- Neighbouring ring vertices share an edge: radial coupling `βr`. -/
example (βr σ π γ : ℝ) : pentagonalBipyramidHamiltonian βr σ π γ (2, 0) (3, 0) = βr := by
  simp [pentagonalBipyramidHamiltonian, cageMatrix, pbpAdj, skEntry]

/-- Non-vacuity witness: eight bonding levels at the witness point. -/
theorem pentagonalBipyramid_witness :
    bondingCount (pentagonalBipyramidHamiltonian (-1) 1 (-1) 1) = 8 :=
  pentagonalBipyramid_eight_bonding (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `B₇H₇²⁻` satisfies the closed-shell hypothesis at the witness point. -/
example : skeletalElectrons 7 0 0 (-2) =
    2 * (bondingCount (pentagonalBipyramidHamiltonian (-1) 1 (-1) 1) : ℤ) := by
  rw [pentagonalBipyramid_witness]
  norm_num [skeletalElectrons]

/-- Neutral `C₂B₅H₇` satisfies the closed-shell hypothesis at the witness point. -/
example : skeletalElectrons 5 2 0 0 =
    2 * (bondingCount (pentagonalBipyramidHamiltonian (-1) 1 (-1) 1) : ℤ) := by
  rw [pentagonalBipyramid_witness]
  norm_num [skeletalElectrons]

end Coelestis.Inorganic.Test
