import Coelestis.Elasticity.MinimumPotentialEnergy
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Tests for minimum potential energy and the Clapeyron identity (EA-18 extension)

A one-degree-of-freedom spring: `V = ℝ`, stiffness form `a(x, y) = x y` (unit spring), load
`f(v) = 3 v`.

1. **The hypotheses can hold together**: `a` is symmetric, positive definite and coercive with
   `c = 1`, and `u = 3` is a weak solution (`a(3, v) = 3 v = f(v)`).
2. **Known answer**: `Π(v) = v²/2 − 3 v`, so `Π(3) = 9/2 − 9 = −9/2`, matching `−f(u)/2`, and
   `Π(5) − Π(3) = (25/2 − 15) + 9/2 = 2 = (5 − 3)²/2`.
3. **Strict minimality used**: `Π(3) < Π(5)`.
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity LeanSolid.Elastostatics

/-- Unit spring stiffness form `a(x, y) = x y`. -/
private noncomputable abbrev springForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

/-- Load `f(v) = 3 v`. -/
private noncomputable abbrev springLoad : ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ 3

private theorem springForm_symm : ∀ x y : ℝ, springForm x y = springForm y x := by
  intro x y
  simp only [springForm, ContinuousLinearMap.mul_apply']
  ring

private theorem springForm_posDef : ∀ w : ℝ, w ≠ 0 → 0 < springForm w w := by
  intro w hw
  simp only [springForm, ContinuousLinearMap.mul_apply']
  exact mul_self_pos.mpr hw

private theorem springForm_coercive : ∀ w : ℝ, 1 * ‖w‖ ^ 2 ≤ springForm w w := by
  intro w
  simp only [springForm, ContinuousLinearMap.mul_apply', Real.norm_eq_abs, sq_abs, one_mul]
  exact (sq w).le

private theorem spring_weakSolution : IsWeakSolution springForm springLoad 3 := by
  intro v
  simp [springForm, springLoad]

/-- Test 1: all hypotheses of the strict-minimality and coercive theorems hold together. -/
example : potentialEnergy springForm springLoad 3 < potentialEnergy springForm springLoad 5 :=
  potentialEnergy_lt springForm_symm springForm_posDef spring_weakSolution (by norm_num)

example (v : ℝ) :
    1 / 2 * ‖v - 3‖ ^ 2 ≤
      potentialEnergy springForm springLoad v - potentialEnergy springForm springLoad 3 :=
  potentialEnergy_sub_ge_of_coercive springForm_symm springForm_coercive spring_weakSolution v

/-- Test 2: known equilibrium energy `Π(3) = −9/2`. -/
example : potentialEnergy springForm springLoad 3 = -9 / 2 := by
  simp only [potentialEnergy, springForm, springLoad, ContinuousLinearMap.mul_apply']
  norm_num

/-- Test 2 (continued): the theorem's value `−f(u)/2` agrees with the direct value. -/
example : -(springLoad 3 / 2) = -9 / 2 := by
  simp only [springLoad, ContinuousLinearMap.mul_apply']
  norm_num

/-- Test 2 (continued): known energy gap `Π(5) − Π(3) = 2`. -/
example : potentialEnergy springForm springLoad 5 - potentialEnergy springForm springLoad 3 = 2 := by
  rw [potentialEnergy_sub_eq springForm_symm spring_weakSolution 5]
  simp only [springForm, ContinuousLinearMap.mul_apply']
  norm_num

end Coelestis.Elasticity.Test
