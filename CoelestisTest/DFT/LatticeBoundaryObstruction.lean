import Coelestis.DFT.LatticeBoundaryObstruction
import Mathlib.Tactic.NormNum

/-! # A two-site dimer with nonzero hopping excludes the site-supported ket. -/
namespace CoelestisTest.DFT

open Coelestis.DFT QM.Finite Matrix

private def H : Matrix Bool Bool ℝ := fun i j ↦ if i = j then 0 else -1

example : ¬ IsGroundState H (fun b ↦ if b then 0 else 1) := by
  apply hopping_excludes_localized_ground (i := false) (j := true)
  · ext i j
    cases i <;> cases j <;> rfl
  · decide
  · norm_num [H]
  · norm_num
  · intro k h
    cases k <;> simp_all

/-! ### DF-29.2 tests (appended 2026-12-25 by Claude Opus 5.5 medium) -/

-- Known answers: the hopping entry and the nodal amplitude.
example : triangleHopping 1 0 1 = 1 := by simp [triangleHopping]
example : triangleNodalState 2 = 0 := by simp [triangleNodalState]

-- Witness at `t = 1`: the hypotheses of DF-29.1 hold for the target site 2
-- (nonzero hopping from it), yet a ground state has zero density there.
example : IsGroundState (triangleHopping 1) triangleNodalState ∧
    triangleHopping 1 0 2 ≠ 0 ∧ triangleNodalState 2 ^ 2 = 0 := by
  obtain ⟨-, hHop, -, hGround, hDens, -⟩ := triangle_ground_density_vanishes (t := 1) one_pos
  exact ⟨hGround, hHop 0 2 (by decide), by simpa using congrFun hDens 2⟩

end CoelestisTest.DFT
