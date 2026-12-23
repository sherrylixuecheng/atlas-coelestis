import Coelestis.NuclearPhysics.GamowBracketUniformBound

open Coelestis.NuclearPhysics

open Stoodfast.Fields.Nuclear.AlphaDecay

example : Real.sqrt 0 ≤ Real.pi / 2 - bracket 0 :=
  (gamow_bracket_deficit_bounds (x := 0) (by norm_num) (by norm_num)).1

example : bracket 1 = 0 := by simp [bracket]

/-- Interior point `x = 1/4`: the deficit lies between `√(1/4) = 1/2` and `(π/2 + 1)/2`. -/
example : 1 / 2 ≤ Real.pi / 2 - bracket (1 / 4) ∧
    Real.pi / 2 - bracket (1 / 4) ≤ (Real.pi / 2 + 1) * (1 / 2) := by
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := gamow_bracket_deficit_bounds (x := 1 / 4) (by norm_num) (by norm_num)
  rw [hs] at h
  exact h

/-- Endpoint `x = 1`: the deficit is `π/2`, and the theorem gives `1 ≤ π/2 ≤ π/2 + 1`. -/
example : 1 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2 + 1 := by
  have h := gamow_bracket_deficit_bounds (x := 1) (by norm_num) le_rfl
  have hb : bracket 1 = 0 := by simp [bracket]
  rw [hb, Real.sqrt_one, sub_zero, mul_one] at h
  exact h
