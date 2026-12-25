import Coelestis.Inorganic.SquarePyramidSkeletalModel

/-!
# Tests for the nido square-pyramid skeletal model (IC-09)

Known answers for the restricted matrix elements and a non-vacuity witness at
`βr = -1`, `σ = 1`, `π = -1`, `γ = 1`, where `B₅H₉` fills exactly the seven bonding levels.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic

/-- Apex `+e_z` and base vertex `+e_x` are edge-sharing: radial coupling `βr`. -/
example (βr σ π γ : ℝ) : pyramidHamiltonian βr σ π γ (4, 0) (0, 0) = βr := by
  simp [pyramidHamiltonian, pyrSite, octEntry, octPos, dot3]

/-- Opposite base vertices `+e_x` and `-e_x` do not interact. -/
example (βr σ π γ : ℝ) : pyramidHamiltonian βr σ π γ (0, 0) (1, 0) = 0 := by
  simp [pyramidHamiltonian, pyrSite, octEntry, octPos, dot3]

/-- Non-vacuity witness: the square pyramid has seven bonding levels at the witness point. -/
theorem pyramid_witness : bondingCount (pyramidHamiltonian (-1) 1 (-1) 1) = 7 :=
  squarePyramid_seven_bonding (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `B₅H₉` satisfies the closed-shell hypothesis at the witness point. -/
example : skeletalElectrons 5 0 4 0 =
    2 * (bondingCount (pyramidHamiltonian (-1) 1 (-1) 1) : ℤ) := by
  rw [pyramid_witness]
  norm_num [skeletalElectrons]

/-- At the witness point the closed-shell neutral square-pyramidal borane is `B₅H₉`. -/
example (h : ℕ) (hFill : skeletalElectrons 5 0 h 0 =
    2 * (bondingCount (pyramidHamiltonian (-1) 1 (-1) 1) : ℤ)) : h = 4 :=
  squarePyramid_borane_extra_hydrogens (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h hFill

end Coelestis.Inorganic.Test
