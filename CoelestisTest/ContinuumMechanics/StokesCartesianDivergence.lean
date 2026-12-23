import Coelestis.ContinuumMechanics.StokesCartesianDivergence

/-! Tests for FL-06 (`StokesCartesianDivergence`).

Known answers for the Euclidean radius (`|(3,4,0)| = 5`) and the velocity
ansatz, and a witness for `stokes_cartesian_divergence_formula` with
`A r = B r = r` (so `a' = b' = 1`), axis `e = (1,0,0)` and point `x = (1,0,0)`
at radius 1. -/

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.ContinuumMechanics

example : stokesCartesianRadius (fun _ => 0) = 0 := by simp [stokesCartesianRadius]

/-- Known answer: the radius of `(3, 4, 0)` is `5`. -/
example : stokesCartesianRadius ![3, 4, 0] = 5 := by
  have hsum : (∑ j, (![3, 4, 0] : Fin 3 → ℝ) j ^ 2) = 5 ^ 2 := by
    norm_num [Fin.sum_univ_three]
  rw [stokesCartesianRadius, hsum, Real.sqrt_sq (by norm_num)]

/-- Known answer: with `A = 0`, `B = 1` the velocity is `(e ⋅ x) x`. -/
example : stokesCartesianVelocity (fun _ => 0) (fun _ => 1) ![1, 0, 0] ![2, 5, 0] 1 = 10 := by
  norm_num [stokesCartesianVelocity, Fin.sum_univ_three]

private theorem stokesTest_radius_pos : 0 < stokesCartesianRadius ![1, 0, 0] := by
  unfold stokesCartesianRadius
  apply Real.sqrt_pos.mpr
  norm_num [Fin.sum_univ_three]

/-- Witness: all hypotheses hold for linear profiles `A r = B r = r` at a point off the origin. -/
example :
    (∑ i : Fin 3, deriv (fun t : ℝ => stokesCartesianVelocity (fun r => r) (fun r => r) ![1, 0, 0]
        (Function.update ![1, 0, 0] i t) i) ((![1, 0, 0] : Fin 3 → ℝ) i)) =
      (1 / stokesCartesianRadius ![1, 0, 0] + stokesCartesianRadius ![1, 0, 0] * 1 +
        4 * stokesCartesianRadius ![1, 0, 0]) *
        (∑ j, (![1, 0, 0] : Fin 3 → ℝ) j * (![1, 0, 0] : Fin 3 → ℝ) j) :=
  stokes_cartesian_divergence_formula (fun r => r) (fun r => r) ![1, 0, 0] ![1, 0, 0] 1 1
    stokesTest_radius_pos (hasDerivAt_id' _) (hasDerivAt_id' _)

end Coelestis.ContinuumMechanics
