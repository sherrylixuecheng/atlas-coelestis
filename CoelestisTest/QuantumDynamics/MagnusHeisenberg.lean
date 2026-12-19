import Coelestis.QuantumDynamics.MagnusHeisenberg

open Coelestis.QuantumDynamics


/-- The upper right entry contains a genuine quadratic term. -/
example : magnusTriangularExp 2 3 0 0 2 = 3 := by
  norm_num [magnusTriangularExp, magnusTriangular, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
