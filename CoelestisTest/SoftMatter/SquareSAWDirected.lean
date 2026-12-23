import Coelestis.SoftMatter.SquareSAWDirected

/-! Checks for the partially directed lower bound for square-lattice walks (PS-62). -/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Coelestis.SoftMatter

-- South, east, and north is a legal walk with both signs of vertical step.
private def testWord (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else if i = 1 then 0 else 2

example : IsSAW (fun i => (testWord i).succ) := by
  refine square_saw_eastward_isSAW testWord ?_
  decide

-- The orientation agrees with the imported convention for the four unit steps.
example : sawPoint (fun i => (testWord i).succ) (2 : Fin 4) = (1, -1) := by
  calc
    sawPoint (fun i => (testWord i).succ) (2 : Fin 4) =
        sqStep (testWord 0).succ + sqStep (testWord 1).succ :=
      sawPoint_two (fun i => (testWord i).succ) (by decide) (by decide)
    _ = (1, -1) := by decide

-- Known answer at length 2: twelve walks, and the bound gives `(1 + √2)² ≤ 12`.
example : (1 + Real.sqrt 2) ^ 2 ≤ 12 := by
  have h := square_saw_count_one_add_sqrt_two_pow_le 2
  rw [sawCount_two] at h
  exact_mod_cast h

-- The connective-constant bracket is consistent: `1 + √2 ≤ 71/25`.
example : 1 + Real.sqrt 2 ≤ 71 / 25 := by
  obtain ⟨μ, hlow, hhigh, -, -⟩ := square_saw_connective_constant_ge_one_add_sqrt_two
  exact hlow.trans hhigh
