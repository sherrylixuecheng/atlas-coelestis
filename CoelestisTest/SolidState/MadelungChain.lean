import Coelestis.SolidState.MadelungChain

/-!
# Tests for SS-07 · Madelung constant of the one-dimensional ionic chain

1. **The hypotheses can hold together** (the statement is not vacuous): the energy theorem only
   assumes a positive spacing, e.g. `a = 1`; its conclusion is then a genuine limit statement.
2. **Known answers**:
   * the nearest-neighbour shell (`N = 1`, two ions of opposite charge at distance `a`) gives the
     Madelung partial sum `2`, and the first two shells give `2 (1 - 1/2) = 1`;
   * the single site terms: the nearest neighbour attracts (`+1`), the second neighbour repels
     (`-1/2`);
   * with `k = q = a = 1` the first shell contributes energy `-2`;
   * the limit `2 log 2` lies strictly between the shell partial sums `1` and `2`.
-/

namespace Coelestis.SolidState.Test

open Coelestis.SolidState Finset

/-- Test 1: the hypothesis of `chain_reference_energy_tendsto` can hold. -/
example : Filter.Tendsto (chainReferenceEnergy 1 1 1) Filter.atTop
    (nhds (-(2 * Real.log 2) * 1 * 1 ^ 2 / 1)) :=
  chain_reference_energy_tendsto 1 1 1 one_pos

/-- The first shell `0 < |j| ≤ 1` is `{-1, 1}`. -/
private theorem shell_one : (Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).erase 0 = {-1, 1} := by decide

/-- The first two shells `0 < |j| ≤ 2` are `{-2, -1, 1, 2}`. -/
private theorem shell_two : (Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).erase 0 = {-2, -1, 1, 2} := by decide

/-- Test 2a: site terms of the nearest and next-nearest neighbours. -/
example : chainMadelungTerm 1 = 1 ∧ chainMadelungTerm (-2) = -1 / 2 := by
  constructor <;> norm_num [chainMadelungTerm]

/-- Test 2b: the nearest-neighbour shell gives Madelung partial sum `2`. -/
example : chainMadelungPartialSum 1 = 2 := by
  rw [chainMadelungPartialSum, shell_one]
  norm_num [chainMadelungTerm]

/-- Test 2c: the first two shells give `2 (1 - 1/2) = 1`. -/
example : chainMadelungPartialSum 2 = 1 := by
  rw [chainMadelungPartialSum, shell_two]
  norm_num [chainMadelungTerm]

/-- Test 2d: with `k = q = a = 1` the first shell has energy `-2`. -/
example : chainReferenceEnergy 1 1 1 1 = -2 := by
  rw [chainReferenceEnergy, shell_one]
  norm_num

/-- Test 2e: the Madelung constant `2 log 2` lies between the shell partial sums `1` and `2`. -/
example : 1 < 2 * Real.log 2 ∧ 2 * Real.log 2 < 2 := by
  constructor
  · have := Real.log_two_gt_d9; linarith
  · have := Real.log_two_lt_d9; linarith

end Coelestis.SolidState.Test
