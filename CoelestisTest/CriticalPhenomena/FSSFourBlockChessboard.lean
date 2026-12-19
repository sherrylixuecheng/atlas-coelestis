import Coelestis.CriticalPhenomena.FSSFourBlockChessboard

/-! # CP-18 · Independent one-state halves attain equality in the chessboard bound -/

set_option autoImplicit false
open Coelestis.CriticalPhenomena Matrix
open scoped Matrix BigOperators

private def fourWeights (a b c d : ℝ) : ℝ := (a * b * c * d) ^ 2

example (a b c d : ℝ) :
    fourWeights a b c d ^ 4 =
      fourWeights a a a a * fourWeights b b b b * fourWeights c c c c * fourWeights d d d d := by
  unfold fourWeights
  ring

example (a b c d : ℝ) :
    fourWeights a b c d ^ 4 ≤
      fourWeights a a a a * fourWeights b b b b * fourWeights c c c c * fourWeights d d d d := by
  let W (x y : ℝ) (_ : Unit) : ℝ := (x * y) ^ 2
  apply fss_four_block_chessboard (ι := Unit) (κ := Unit)
    ∅ ∅ (fun _ => 0) (fun _ => 0) (by simp) (by simp) (fun _ _ => 0) (fun _ _ => 0)
    W W fourWeights (fun _ _ _ _ => sq_nonneg _) _ _ a b c d
  all_goals
    intro p q r s
    simp [fourWeights, W, dotProduct, Matrix.mulVec] <;> ring
