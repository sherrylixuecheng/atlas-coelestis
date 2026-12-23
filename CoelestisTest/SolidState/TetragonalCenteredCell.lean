import Coelestis.SolidState.TetragonalCenteredCell

/-! # Centering and metric examples for doubled tetragonal coordinates. -/

set_option autoImplicit false
namespace Coelestis.SolidState

example : tetragonalReindex (1, 1, 0) = (2, 0, 0) := by decide

example : tetragonalReindex (1, 0, 1) = (1, 1, 1) := by decide

example : (1 : ℝ) ^ 2 * (1 ^ 2 + 0 ^ 2) + 2 ^ 2 * 1 ^ 2 =
    (1 ^ 2 / 2) * (1 ^ 2 + 1 ^ 2) + 2 ^ 2 * 1 ^ 2 := by
  simpa using tetragonal_reindex_metric 1 2 1 0 1

/-- Known answer at generic data `a = 3`, `c = 5`, `(x, y, z) = (2, -1, 4)`: both
metric expressions equal `445`. -/
example : (3 : ℝ) ^ 2 * (2 ^ 2 + (-1) ^ 2) + 5 ^ 2 * 4 ^ 2 = 445 ∧
    (3 : ℝ) ^ 2 * (2 ^ 2 + (-1) ^ 2) + 5 ^ 2 * 4 ^ 2 =
      (3 ^ 2 / 2) * ((2 + -1) ^ 2 + (2 - -1) ^ 2) + 5 ^ 2 * 4 ^ 2 :=
  ⟨by norm_num, tetragonal_reindex_metric 3 5 2 (-1) 4⟩

/-- The base-centered point `(3, 1, 0)` reindexes to the primitive point `(4, 2, 0)`,
which lies in the image described by `tetragonal_base_to_primitive`. -/
example : tetragonalReindex (3, 1, 0) = (4, 2, 0) ∧
    ((4, 2, 0) : ℤ × ℤ × ℤ) ∈
      tetragonalReindex '' {p : ℤ × ℤ × ℤ | p.1 % 2 = p.2.1 % 2 ∧ p.2.2 % 2 = 0} := by
  refine ⟨by decide, ?_⟩
  rw [tetragonal_base_to_primitive]
  decide

end Coelestis.SolidState
