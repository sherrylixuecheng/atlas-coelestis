import Coelestis.QuantumDynamics.FeynmanPathSum

/-!
# Tests for QD-09 · Finite-configuration time-sliced path sum

An asymmetric two-site kernel checks the ordering of the source and
destination. A zero kinetic Hamiltonian and a nonzero real potential
witness the hypotheses of the convergence theorem.
-/

namespace Coelestis.QuantumDynamics.FeynmanPathSumTest

open Filter
open scoped Matrix.Norms.Operator Topology

/-- The one intermediate configuration can be either site. The two weights are
`3 * 0` and `1 * 3` for a path from site 0 to site 1. -/
example : timeSlicedPathSum (!![0, 2; 3, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 0 = 3 := by
  norm_num [timeSlicedPathSum_eq_pow, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- For a diagonal Hamiltonian the phase is local to the source site. -/
example : kineticPotentialSlice (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (fun i => if i = 1 then 2 else 3) 1 1 1 = Complex.exp (-Complex.I * 2) := by
  simp [kineticPotentialSlice]

/-- The limit statement applies to the finite two-site Hamiltonian `2 I`. -/
example :
    Tendsto (fun n : ℕ =>
      timeSlicedPathSum
        (kineticPotentialSlice (0 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 2)
          (1 / (n + 1 : ℕ))) n 1 1) atTop
      (𝓝 (NormedSpace.exp ((-Complex.I) •
        Matrix.diagonal (fun _ : Fin 2 => (2 : ℂ))) 1 1)) := by
  have hKinetic : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_zero
  simpa using tendsto_timeSlicedPathSum 0 (fun _ : Fin 2 => 2) 1 hKinetic 1 1

/-- Two-site hopping `σₓ`, which does not commute with the non-constant potential `(0, 1)`. -/
private def hopping : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma hopping_hermitian : hopping.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hopping, Matrix.conjTranspose_apply]

/-- Kinetic and potential parts do not commute, so every finite slicing carries a Trotter
error; the limit theorem still recovers the propagator of `σₓ + diag(0, 1)`. -/
example : hopping * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then 0 else 1 : ℝ) : ℂ)) ≠
    Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then 0 else 1 : ℝ) : ℂ)) * hopping := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [hopping, Matrix.mul_apply, Fin.sum_univ_two] at this

example :
    Tendsto (fun n : ℕ =>
      timeSlicedPathSum
        (kineticPotentialSlice hopping (fun i => if i = 0 then 0 else 1) (1 / (n + 1 : ℕ)))
          n 1 0) atTop
      (𝓝 (NormedSpace.exp ((-((1 : ℝ) : ℂ) * Complex.I) •
        (hopping + Matrix.diagonal fun i : Fin 2 =>
          (((if i = 0 then 0 else 1 : ℝ)) : ℂ))) 1 0)) :=
  tendsto_timeSlicedPathSum hopping (fun i => if i = 0 then 0 else 1) 1 hopping_hermitian 1 0

end Coelestis.QuantumDynamics.FeynmanPathSumTest
