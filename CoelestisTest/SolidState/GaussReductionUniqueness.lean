import Coelestis.SolidState.GaussReductionUniqueness

/-!
Every pair is an integer combination of itself; the hexagonal boundary Gram data have two reduced
choices.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b₁ b₂ : E) :
    IntegerCombinations b₁ b₂ b₁ b₂ :=
  ⟨1, 0, 0, 1, by simp, by simp⟩

/-- Hexagonal boundary: with Gram entries `(1, 1/2, 1)`, replacing `b₂` by `b₂ - b₁` gives
`(1, -1/2, 1)`, again reduced. -/
example : (1 : ℝ) - 2 * (1 / 2) + 1 = 1 ∧ (1 / 2 : ℝ) - 1 = -(1 / 2) ∧
    2 * |(-(1 / 2) : ℝ)| ≤ 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_neg, abs_of_pos (by norm_num)]
  norm_num

end Coelestis.SolidState.Test
