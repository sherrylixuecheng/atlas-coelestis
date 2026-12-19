import Coelestis.Surface.WulffGridRigidity

/-! SF-09 tests for equality and for excluding a two-cell set with a gap. -/

set_option autoImplicit false
namespace Coelestis.Surface

open Finset

private def cell : Finset (ℤ × ℤ) := {(0, 0)}
private def gap : Finset (ℤ × ℤ) := {(0, 0), (0, 2)}

example : (wulffGridPerimeter cell 1 1) ^ 2 = 16 * 1 * 1 * (cell.card : ℝ) := by
  have hCounts : (wulffGridEdges cell 1).card = 1 ∧
      (wulffGridEdges cell (-1)).card = 1 ∧
      (wulffGridEdges (cell.image Prod.swap) 1).card = 1 ∧
      (wulffGridEdges (cell.image Prod.swap) (-1)).card = 1 := by decide
  rcases hCounts with ⟨h₁, h₂, h₃, h₄⟩
  rw [wulffGridPerimeter, h₁, h₂, h₃, h₄]
  norm_num [cell]

example : (wulffGridPerimeter gap 1 1) ^ 2 ≠ 16 * 1 * 1 * (gap.card : ℝ) := by
  intro h
  have hRigid := wulff_grid_perimeter_rigidity gap 1 1 (by norm_num) (by norm_num) h
  have hMem : (1 : ℤ) ∈ gap.image Prod.snd :=
    hRigid.2.2.2 0 (by decide) 2 (by decide) 1 (by decide) (by decide)
  exact (by decide : (1 : ℤ) ∉ gap.image Prod.snd) hMem

end Coelestis.Surface
