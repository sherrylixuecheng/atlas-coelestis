import Coelestis.Elasticity.PrandtlTorqueRectangle

/-!
# Tests for EA-19 · Torque on a rectangle

1. Nonvacuity: `Φ = (1 - x²)(1 - y²)` on the square `[-1, 1]²` satisfies every hypothesis.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

/-- Test 1: the product function vanishing on the four sides. -/
example : (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      (x * -(-2 * x * (1 - y ^ 2)) - y * ((1 - x ^ 2) * (-2 * y)))) =
    2 * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (1 - x ^ 2) * (1 - y ^ 2) := by
  have hSquare : ∀ s : ℝ, HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s := fun s =>
    (((hasDerivAt_id' s).fun_pow 2).const_sub 1).congr_deriv (by norm_num)
  refine prandtl_torque_rectangle (Φ := fun x y => (1 - x ^ 2) * (1 - y ^ 2))
    (Φ₁ := fun x y => -2 * x * (1 - y ^ 2)) (Φ₂ := fun x y => (1 - x ^ 2) * (-2 * y))
    ?_ ?_ ?_ (fun x y => (hSquare x).mul_const _) (fun x y => (hSquare y).const_mul _)
    ?_ ?_ ?_ ?_
  · unfold Function.uncurry
    fun_prop
  · unfold Function.uncurry
    fun_prop
  · unfold Function.uncurry
    fun_prop
  all_goals
    intro s _
    norm_num

end Coelestis.Elasticity.Test
