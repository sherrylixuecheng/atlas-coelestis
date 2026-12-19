import Coelestis.Surface.WulffClippedRectangle

/-! Known answers for the five-normal Wulff problem in SF-09. -/

set_option autoImplicit false

open Coelestis.Surface
open scoped Pointwise

namespace CoelestisTest.Surface

/-- The half-spaces with four unit axis offsets and diagonal offset one
produce a 2-by-2 square with a unit corner cut. -/
example : ((1, 0) : ℝ × ℝ) ∈ clippedRectangle 2 2 1 := by
  have h := (clippedRectangle_wulff_coordinates 1 1 1 1 1 0 1).mp (by norm_num)
  norm_num at h
  exact h

/-- Two copies add to the twice-dilated corner-cut square. -/
example : clippedRectangle 2 2 1 + clippedRectangle 2 2 1 = clippedRectangle 4 4 2 := by
  have h :=
    clippedRectangle_minkowski_add (u₁ := 2) (v₁ := 2) (d₁ := 1)
      (u₂ := 2) (v₂ := 2) (d₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- A distinct rectangle of the same area has energy 15/2 versus the Wulff energy 7. -/
example :
    clippedRectangleArea (7 / 4) 2 0 = clippedRectangleArea 2 2 1 ∧
    clippedRectangleEnergy 2 2 1 (7 / 4) 2 0 = 15 / 2 ∧
    clippedRectangleEnergy 2 2 1 2 2 1 = 7 := by
  norm_num [clippedRectangleArea, clippedRectangleEnergy]

example : clippedRectangleEnergy 2 2 1 2 2 1 < clippedRectangleEnergy 2 2 1 (7 / 4) 2 0 := by
  obtain ⟨hLe, hEq⟩ :=
    clippedRectangle_wulff_minimizes (a := 2) (b := 2) (c := 1)
      (u := 7 / 4) (v := 2) (d := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [clippedRectangleArea])
  exact lt_of_le_of_ne hLe (fun h => by
    have hWidth := (hEq.mp h.symm).1
    norm_num at hWidth)

end CoelestisTest.Surface
