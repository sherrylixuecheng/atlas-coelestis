import Coelestis.NuclearPhysics.GamowBracketUniformBound

open Coelestis.NuclearPhysics

open Stoodfast.Fields.Nuclear.AlphaDecay

example : Real.sqrt 0 ≤ Real.pi / 2 - bracket 0 :=
  (gamow_bracket_deficit_bounds (x := 0) (by norm_num) (by norm_num)).1

example : bracket 1 = 0 := by simp [bracket]
