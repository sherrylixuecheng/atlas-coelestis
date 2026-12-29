import Coelestis.Elasticity.PrandtlTorqueRectangle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for EA-19 · Torque on a rectangle

1. Nonvacuity: `Φ = (1 - x²)(1 - y²)` on the square `[-1, 1]²` satisfies every hypothesis.
2. Known answer: constant shear on `[0, 1]²` gives torque `1/2`, with the `x` interval reversed
   in the oriented representation.

Draft author: Claude Opus 5.6.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

/-- Test 1: the product function vanishing on the four sides. -/
example : (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      (x * -(-2 * x * (1 - y ^ 2)) - y * ((1 - x ^ 2) * (-2 * y)))) =
    2 * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (1 - x ^ 2) * (1 - y ^ 2) := by
  have hSquare : ∀ s : ℝ, HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s := fun s =>
    ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by norm_num)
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

open MeasureTheory Set ContinuumMechanics.Torsion

example : torque (fun _ => 0) (fun _ => 1) (uIcc (1 : ℝ) 0 ×ˢ uIcc (0 : ℝ) 1) = 1 / 2 := by
  have hIntegrable : IntegrableOn (fun p : ℝ × ℝ => p.1)
      (uIcc (1 : ℝ) 0 ×ˢ uIcc (0 : ℝ) 1) :=
    continuous_fst.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have h := rectangle_iterated_integral_eq_signed_torque
    (a := 1) (b := 0) (c := 0) (d := 1)
    (τ₁₃ := fun _ => 0) (τ₂₃ := fun _ => 1) (by simpa only [mul_one, mul_zero, sub_zero]
      using hIntegrable)
  simp only [mul_one, mul_zero, sub_zero] at h
  norm_num [intervalIntegral.integral_const, smul_eq_mul, integral_id] at h ⊢
  exact h.symm

end Coelestis.Elasticity.Test
