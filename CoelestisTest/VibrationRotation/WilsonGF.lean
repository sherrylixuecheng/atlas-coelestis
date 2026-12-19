import Coelestis.VibrationRotation.WilsonGF
import Mathlib.Tactic.NormNum

/-! # One internal coordinate with nonunit mass scaling. -/
namespace CoelestisTest.VibrationRotation

open Coelestis.VibrationRotation Matrix

private def C : Matrix Unit Unit ℝ := fun _ _ ↦ 2
private def F : Matrix Unit Unit ℝ := fun _ _ ↦ 3
private def x : Unit → ℝ := fun _ ↦ 1

example : C *ᵥ x ≠ 0 := by
  apply (wilsonGF_to_internal C F (ν := 12) (by norm_num) (x := x) ?_ ?_).1
  · intro h
    have := congrFun h ()
    norm_num [x] at this
  · funext j
    norm_num [C, F, x, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]

example : (C *ᵥ x) () = 2 := by
  norm_num [C, x, Matrix.mulVec, dotProduct, Fintype.sum_unique]

end CoelestisTest.VibrationRotation
