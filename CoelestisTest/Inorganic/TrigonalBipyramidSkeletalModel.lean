import Coelestis.Inorganic.TrigonalBipyramidSkeletalModel

/-!
# Tests for the trigonal-bipyramid skeletal model (IC-09)

Known answers for the geometry and the matrix elements, and a non-vacuity witness at
`βr = -1`, `σ = 1`, `π = -1`, `γ = 1` (inside `0 ≤ σ ≤ -9π`), where `B₅H₅²⁻` and `C₂B₃H₅`
fill exactly the six bonding levels.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic QuadraticAlgebra

/-- The equatorial vertex `3` sits at `(-1/2, √3/2, 0)`. -/
example : tbpPos 3 0 = -1 / 2 ∧ tbpPos 3 1 = Real.sqrt 3 / 2 := by
  have hX : tbpPosQ 3 0 = -1 / 2 := rfl
  have hY : tbpPosQ 3 1 = ω / 2 := rfl
  constructor
  · rw [tbpPos, hX, map_div₀, map_neg, map_one, map_ofNat]
  · rw [tbpPos, hY, map_div₀, map_ofNat, sqrt3Hom_apply]
    simp

/-- The apices do not interact. -/
example (βr σ π γ : ℝ) : trigonalBipyramidHamiltonian βr σ π γ (0, 0) (1, 0) = 0 := by
  simp [trigonalBipyramidHamiltonian, cageMatrix, tbpAdj]

/-- Apex and equatorial vertex share an edge: radial coupling `βr`. -/
example (βr σ π γ : ℝ) : trigonalBipyramidHamiltonian βr σ π γ (0, 0) (2, 0) = βr := by
  simp [trigonalBipyramidHamiltonian, cageMatrix, tbpAdj, skEntry]

/-- Non-vacuity witness: six bonding levels at the witness point. -/
theorem trigonalBipyramid_witness :
    bondingCount (trigonalBipyramidHamiltonian (-1) 1 (-1) 1) = 6 :=
  trigonalBipyramid_six_bonding (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `B₅H₅²⁻` satisfies the closed-shell hypothesis at the witness point. -/
example : skeletalElectrons 5 0 0 (-2) =
    2 * (bondingCount (trigonalBipyramidHamiltonian (-1) 1 (-1) 1) : ℤ) := by
  rw [trigonalBipyramid_witness]
  norm_num [skeletalElectrons]

/-- Neutral `1,5-C₂B₃H₅` satisfies the closed-shell hypothesis at the witness point. -/
example : skeletalElectrons 3 2 0 0 =
    2 * (bondingCount (trigonalBipyramidHamiltonian (-1) 1 (-1) 1) : ℤ) := by
  rw [trigonalBipyramid_witness]
  norm_num [skeletalElectrons]

end Coelestis.Inorganic.Test
