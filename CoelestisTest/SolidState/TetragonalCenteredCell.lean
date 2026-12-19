import Coelestis.SolidState.TetragonalCenteredCell

/-! # Centering and metric examples for doubled tetragonal coordinates. -/

set_option autoImplicit false
namespace Coelestis.SolidState

example : tetragonalReindex (1, 1, 0) = (2, 0, 0) := by decide

example : tetragonalReindex (1, 0, 1) = (1, 1, 1) := by decide

example : (1 : ℝ) ^ 2 * (1 ^ 2 + 0 ^ 2) + 2 ^ 2 * 1 ^ 2 =
    (1 ^ 2 / 2) * (1 ^ 2 + 1 ^ 2) + 2 ^ 2 * 1 ^ 2 := by
  simpa using tetragonal_reindex_metric 1 2 1 0 1

end Coelestis.SolidState
