import Coelestis.QuantumDynamics.MagnusHeisenberg

/-!
# Tests for the triangular Magnus evolution

Non-vacuity: constant generators `a = 1`, `b = 2`, `c = 0` are continuous, so
`magnusTriangular_exact` yields a propagator with `U 0 = 1` solving the
time-dependent equation. Known answers: the upper-right entry of the
quadratic exponential is `c + a b / 2`, and through `magnusTriangularExp_eq_exp`
the same value is the entry of the matrix exponential.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

/-- Known answer: the upper-right entry contains the quadratic term `a b / 2`. -/
example : magnusTriangularExp 2 3 0 0 2 = 3 := by
  norm_num [magnusTriangularExp, magnusTriangular, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

open scoped Matrix.Norms.Operator in
/-- Through the theorem, the same entry of the genuine matrix exponential is `3`. -/
example : NormedSpace.exp (magnusTriangular 2 3 0) 0 2 = 3 := by
  rw [← magnusTriangularExp_eq_exp]
  norm_num [magnusTriangularExp, magnusTriangular, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Non-vacuity: constant continuous generators give a propagator starting at the identity
and solving the Schrödinger-type equation for the constant generator. -/
example : ∃ U : ℝ → Matrix (Fin 3) (Fin 3) ℂ,
    U 0 = 1 ∧ ∀ t, HasDerivAt U (magnusTriangular 1 2 0 * U t) t := by
  obtain ⟨h0, hd⟩ := magnusTriangular_exact (fun _ => (1 : ℂ)) (fun _ => 2) (fun _ => 0)
    continuous_const continuous_const continuous_const
  refine ⟨_, ?_, hd⟩
  exact h0

end Coelestis.QuantumDynamics
