import Coelestis.QuantumDynamics.Redfield
import Mathlib.LinearAlgebra.Matrix.Notation

/-! QD-12 regression tests for a pair of qubits and a nonzero imaginary bath correlation. -/

namespace Coelestis.QuantumDynamics

open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory

private noncomputable def spinX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private noncomputable def spinY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private noncomputable def spinZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private noncomputable def ground : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private theorem spinX_hermitian : spinX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinX, Matrix.conjTranspose_apply]

private theorem spinY_hermitian : spinY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinY, Matrix.conjTranspose_apply, Complex.star_def]

private theorem ground_hermitian : ground.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ground, Matrix.conjTranspose_apply]

private theorem correlation : (spinX * spinY * ground).trace = Complex.I := by
  norm_num [spinX, spinY, ground, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

example : ground.trace = 1 := by
  norm_num [ground, Matrix.trace, Fin.sum_univ_two]

set_option backward.isDefEq.respectTransparency false in
example : Integrable (fun _ : ℝ => spinX) (Measure.dirac 0) := integrable_const _

example :
    let P := Matrix.kronecker spinZ spinX;
    let Q := Matrix.kronecker spinX spinY;
    let R := Matrix.kronecker ground ground;
    (-QIT.partialTraceB (P * (Q * R - R * Q) - (Q * R - R * Q) * P)) 1 0 = 2 * Complex.I := by
  dsimp only []
  rw [redfield_pair_partialTrace spinZ spinX ground spinX spinY ground
    spinX_hermitian spinX_hermitian spinY_hermitian ground_hermitian, correlation]
  norm_num [redfieldTerm, spinX, spinZ, ground, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, Complex.star_def, Fin.sum_univ_two]
  ring

end Coelestis.QuantumDynamics
