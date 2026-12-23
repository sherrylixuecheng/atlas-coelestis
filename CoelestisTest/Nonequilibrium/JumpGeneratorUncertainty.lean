import Coelestis.Nonequilibrium.JumpGeneratorUncertainty

open Coelestis.Nonequilibrium

example (x y w z : ℝ) : jumpTestIncrement 0 1 0 0 0 x y w z = z^2 := by
  simp [jump_test_affine]

example (x y w z : ℝ) : jumpTestIncrement 0 0 1 0 0 x y w z = w * (y+z) := by
  simp [jump_test_affine]

/-- All coefficients non-trivial: `A = 2`, `B = 3`, `C = 5`, `u = 1`, `v = 4` at
`x = 1`, `y = 2`, `w = 3`, `z = 1`. Known answer from the definition: `63`. -/
example : jumpTestIncrement 2 3 5 1 4 1 2 3 1 = 63 := by
  norm_num [jumpTestIncrement]
