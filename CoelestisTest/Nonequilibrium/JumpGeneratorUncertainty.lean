import Coelestis.Nonequilibrium.JumpGeneratorUncertainty

open Coelestis.Nonequilibrium

example (x y w z : ℝ) : jumpTestIncrement 0 1 0 0 0 x y w z = z^2 := by
  simp [jump_test_affine]

example (x y w z : ℝ) : jumpTestIncrement 0 0 1 0 0 x y w z = w * (y+z) := by
  simp [jump_test_affine]
