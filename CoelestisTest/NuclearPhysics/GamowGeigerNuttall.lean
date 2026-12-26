import Coelestis.NuclearPhysics.GamowGeigerNuttall

/-! NP-02 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.NuclearPhysics.Test

open Stoodfast.Fields.Nuclear.AlphaDecay

-- Known answer: an empty barrier has zero action.
example : (∫ r in (3 : ℝ)..3, Real.sqrt (3 / r - 1)) = 0 := by simp

-- Known answer: at R = 1, b = 4 the bracket is π/3 − √3/4, so the action is 4π/3 − √3.
example : (∫ r in (1 : ℝ)..4, Real.sqrt (4 / r - 1)) = 4 * bracket (1 / 4) :=
  gamow_barrier_integral (by norm_num) (by norm_num)

-- The two-sided bound is not vacuous at the end point x = 1, where the bracket vanishes.
example : (4 : ℝ) / 3 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ 2 := by
  have h := gamow_bracket_cubic_bounds (x := 1) (by norm_num) le_rfl
  have hOne : bracket 1 = 0 := by simp [bracket]
  rw [hOne, Real.sqrt_one] at h
  constructor <;> linarith [h.1, h.2]

end Coelestis.NuclearPhysics.Test
