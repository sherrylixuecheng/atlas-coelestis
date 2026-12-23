import Coelestis.Surface.WulffGridPerimeter

/-!
# SF-15 · Tests for the lattice Wulff perimeter bound

Non-vacuity: the two-cell domino with weights `a = 2`, `b = 1` (both nonnegative) satisfies
the hypotheses of `wulff_grid_perimeter_bound`; its perimeter `8` attains the bound
`16 · 2 · 1 · 2 = 64 = 8²`. The projection lemma is applied to a disconnected pair with
vertical displacement `1`. Known answers: the disconnected pair has two exposed upper edges,
and the domino has weighted perimeter `8`.
-/

set_option autoImplicit false

namespace Coelestis.Surface

private def rectangle : Finset (ℤ × ℤ) := {(0, 0), (0, 1)}
private def disconnected : Finset (ℤ × ℤ) := {(0, 0), (0, 2)}

/-- Known answer: both cells of the disconnected pair expose their upper edge. -/
example : (wulffGridEdges disconnected 1).card = 2 := by
  decide

/-- Known answer: the domino has weighted perimeter `2 · (1 + 1) + 1 · (2 + 2) = 8`. -/
private theorem rectangle_perimeter : wulffGridPerimeter rectangle 2 1 = 8 := by
  have hCounts : (wulffGridEdges rectangle 1).card = 1 ∧
      (wulffGridEdges rectangle (-1)).card = 1 ∧
      (wulffGridEdges (rectangle.image Prod.swap) 1).card = 2 ∧
      (wulffGridEdges (rectangle.image Prod.swap) (-1)).card = 2 := by decide
  rcases hCounts with ⟨h₁, h₂, h₃, h₄⟩
  norm_num [wulffGridPerimeter, h₁, h₂, h₃, h₄]

/-- Non-vacuity: the bound applies to the domino. -/
example : 16 * 2 * 1 * (rectangle.card : ℝ) ≤ (wulffGridPerimeter rectangle 2 1) ^ 2 :=
  wulff_grid_perimeter_bound rectangle 2 1 (by norm_num) (by norm_num)

/-- The domino attains the bound: `64 = 8²`. -/
example : (wulffGridPerimeter rectangle 2 1) ^ 2 = 16 * 2 * 1 * (rectangle.card : ℝ) := by
  have hCard : rectangle.card = 2 := by decide
  rw [rectangle_perimeter, hCard]
  norm_num

/-- Through `wulff_grid_projection_le_edges`: one occupied column, at most two edges. -/
example : (disconnected.image Prod.fst).card ≤ (wulffGridEdges disconnected 1).card :=
  wulff_grid_projection_le_edges disconnected 1 one_ne_zero

end Coelestis.Surface
