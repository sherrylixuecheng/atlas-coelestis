import Coelestis.Surface.WulffGridPerimeter

namespace Coelestis.Surface

private def rectangle : Finset (ℤ × ℤ) := {(0, 0), (0, 1)}
private def disconnected : Finset (ℤ × ℤ) := {(0, 0), (0, 2)}

example : (wulffGridEdges disconnected 1).card = 2 := by
  decide

example : wulffGridPerimeter rectangle 2 1 = 8 := by
  have hCounts : (wulffGridEdges rectangle 1).card = 1 ∧
      (wulffGridEdges rectangle (-1)).card = 1 ∧
      (wulffGridEdges (rectangle.image Prod.swap) 1).card = 2 ∧
      (wulffGridEdges (rectangle.image Prod.swap) (-1)).card = 2 := by decide
  rcases hCounts with ⟨h₁, h₂, h₃, h₄⟩
  norm_num [wulffGridPerimeter, h₁, h₂, h₃, h₄]

end Coelestis.Surface
