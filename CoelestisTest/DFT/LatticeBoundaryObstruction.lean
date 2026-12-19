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

end CoelestisTest.DFT
