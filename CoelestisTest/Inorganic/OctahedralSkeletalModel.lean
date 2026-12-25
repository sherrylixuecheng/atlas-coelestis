import Coelestis.Inorganic.OctahedralSkeletalModel

/-!
# Tests for the geometric octahedral skeletal model (IC-09)

Known answers for the geometric matrix elements and the block-counting lemmas, and a
non-vacuity witness: the parameter point `βr = -1`, `σ = 1`, `π = -1`, `γ = 1` lies in the region
of `octahedron_seven_bonding`, where `B₆H₆²⁻` fills exactly the seven bonding levels.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic Matrix

/-- Radial–radial coupling between edge-sharing vertices `+e_x` and `+e_y` is `βr`. -/
example (βr σ π γ : ℝ) : octahedronHamiltonian βr σ π γ (0, 0) (2, 0) = βr := by
  simp [octahedronHamiltonian, octEntry, octPos, dot3]

/-- Antipodal vertices `+e_x` and `-e_x` do not interact. -/
example (βr σ π γ : ℝ) : octahedronHamiltonian βr σ π γ (0, 0) (1, 0) = 0 := by
  simp [octahedronHamiltonian, octEntry, octPos, dot3]

/-- Radial hybrid at `+e_x` with the `p_x` orbital at `+e_y`: `-γ`. -/
example (βr σ π γ : ℝ) : octahedronHamiltonian βr σ π γ (0, 0) (2, 2) = -γ := by
  simp [octahedronHamiltonian, octEntry, octPos, octOrb, dot3]

/-- `p_y` at `+e_x` with `p_x` at `+e_y`: half the difference of `ppπ` and `ppσ`. -/
example (βr σ π γ : ℝ) : octahedronHamiltonian βr σ π γ (0, 1) (2, 2) = (π - σ) / 2 := by
  simp [octahedronHamiltonian, octEntry, octPos, octOrb, dot3]
  ring

/-- Known answer for the diagonal count. -/
example : bondingCount (diagonal (![-1, 2, -3] : Fin 3 → ℝ)) = 2 := by
  rw [bondingCount_diagonal]
  have hSet : (Finset.univ.filter fun i => (![-1, 2, -3] : Fin 3 → ℝ) i < 0) = {0, 2} := by
    ext i
    fin_cases i <;> norm_num
  rw [hSet]
  rfl

/-- Known answer for the 2 × 2 block lemma: a two-level dimer has one bonding level. -/
example : bondingCount (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hHerm : (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact bondingCount_two_of_det_neg _ hHerm.splits_charpoly (by simp [Matrix.det_fin_two_of])

/-- Non-vacuity witness: a point of the parameter region gives seven bonding levels. -/
theorem octahedron_witness : bondingCount (octahedronHamiltonian (-1) 1 (-1) 1) = 7 :=
  octahedron_seven_bonding (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `B₆H₆²⁻` satisfies the closed-shell hypothesis at the witness point. -/
example : skeletalElectrons 6 0 0 (-2) =
    2 * (bondingCount (octahedronHamiltonian (-1) 1 (-1) 1) : ℤ) := by
  rw [octahedron_witness]
  norm_num [skeletalElectrons]

/-- At the witness point any closed-shell `B₆H₆^q` is a dianion. -/
example (q : ℤ) (hFill : skeletalElectrons 6 0 0 q =
    2 * (bondingCount (octahedronHamiltonian (-1) 1 (-1) 1) : ℤ)) : q = -2 :=
  octahedron_borane_dianion (by norm_num) (by norm_num) (by norm_num) (by norm_num) q hFill

end Coelestis.Inorganic.Test
