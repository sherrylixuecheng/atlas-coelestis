import Coelestis.Surface.WulffGridScopeClosed

set_option autoImplicit false
namespace Coelestis.Surface

open Finset

private def twoByTwo : Finset (ℤ × ℤ) :=
  {(0, 0), (0, 1), (1, 0), (1, 1)}

example :
    16 * (2 : ℝ) * 1 * (twoByTwo.card : ℝ) =
      (wulffGridPerimeter twoByTwo 2 1) ^ 2 := by
  have hCounts : (wulffGridEdges twoByTwo 1).card = 2 ∧
      (wulffGridEdges twoByTwo (-1)).card = 2 ∧
      (wulffGridEdges (twoByTwo.image Prod.swap) 1).card = 2 ∧
      (wulffGridEdges (twoByTwo.image Prod.swap) (-1)).card = 2 := by decide
  rcases hCounts with ⟨h₁, h₂, h₃, h₄⟩
  rw [wulffGridPerimeter, h₁, h₂, h₃, h₄]
  norm_num [twoByTwo]

example :
    let X := twoByTwo.image Prod.fst
    let Y := twoByTwo.image Prod.snd
    twoByTwo = X ×ˢ Y := by
  have h := wulff_grid_scope_closed twoByTwo 2 1 (by norm_num) (by norm_num)
  have hEq : (wulffGridPerimeter twoByTwo 2 1) ^ 2 =
      16 * 2 * 1 * (twoByTwo.card : ℝ) := by
    norm_num [wulffGridPerimeter, twoByTwo, wulffGridEdges]
  exact (h.2 hEq).1

end Coelestis.Surface
