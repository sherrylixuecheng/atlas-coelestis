import Coelestis.QuantumInformation.ConcatenatedThreshold

/-!
# QI-143 · Tests for the concatenation-tree threshold theorem

Non-vacuity: the three-block majority decoder (the classical repetition code, `n = 3`,
`t = 1`) satisfies the counting hypothesis, and `p = 1/10` lies below the threshold
`C(3, 2) · p = 3/10 < 1`, so every hypothesis of `threshold_failure_tendsto_zero` holds.
Known answers: the weight of the all-faulty level-1 configuration is `p ^ 3`, the majority
decoder corrects a single fault and fails on two, and the level-0 failure probability is `p`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Filter
open scoped Topology

/-- Majority vote over three sub-blocks: the block fails when at least two sub-blocks fail. -/
private def majority3 (v : Fin 3 → Bool) : Bool :=
  decide (2 ≤ (Finset.univ.filter (fun i => v i = true)).card)

private theorem majority3_corrects (v : Fin 3 → Bool) (hFail : majority3 v = true) :
    2 ≤ (Finset.univ.filter (fun i => v i = true)).card :=
  of_decide_eq_true hFail

/-- Non-vacuity: all hypotheses of the headline hold for the repetition code at `p = 1/10`. -/
example : Tendsto (fun k => failureProb 3 (1 / 10) majority3 k) atTop (𝓝 0) := by
  have hChoose : Nat.choose 3 2 = 3 := by decide
  refine threshold_failure_tendsto_zero (by norm_num) (by norm_num) (by norm_num) majority3
    majority3_corrects ?_
  rw [hChoose]
  norm_num

/-- The doubly exponential bound at `p = 1/10`: `p_k ≤ (3/10)^{2^k} / 3`. -/
example (k : ℕ) :
    failureProb 3 (1 / 10) majority3 k ≤ ((Nat.choose 3 2 : ℝ) * (1 / 10)) ^ (2 ^ k)
      / (Nat.choose 3 2 : ℝ) :=
  threshold_double_exponential (by norm_num) (by norm_num) (by norm_num) majority3
    majority3_corrects k

/-- A single faulty sub-block (sub-block `0`). -/
private def oneFault : Fin 3 → Bool := fun i => decide (i = 0)

/-- Two faulty sub-blocks (sub-blocks `0` and `1`). -/
private def twoFaults : Fin 3 → Bool := fun i => decide (i ≠ 2)

/-- Known answer: majority decoding corrects one leaf fault at level 1. -/
example : blockFails 3 majority3 1 oneFault = false := by decide

/-- Known answer: two leaf faults defeat majority decoding at level 1. -/
example : blockFails 3 majority3 1 twoFaults = true := by decide

/-- Three faulty sub-blocks. -/
private def allFaults : Fin 3 → Bool := fun _ => true

/-- Known answer: the all-faulty level-1 configuration has weight `p ^ 3`. -/
example (p : ℝ) : faultWeight 3 p 1 allFaults = p ^ 3 := by
  show (∏ _i : Fin 3, (if true = true then p else 1 - p)) = p ^ 3
  simp

/-- Known answer: the level-0 failure probability is the physical fault probability. -/
example : failureProb 3 (1 / 10) majority3 0 = 1 / 10 :=
  failureProb_zero 3 (1 / 10) majority3

/-- Five votes correct two failures, and the sufficient bound is ten times the
square of the leaf fault probability. -/
example : Tendsto (fun k => failureProb 5 (1 / 10) (majorityFailure 5) k) atTop (𝓝 0) := by
  refine threshold_failure_tendsto_zero_general (t := 2) (by norm_num) (by norm_num)
    (by decide) _ (majorityFailure_corrects 2) ?_
  rw [show Nat.choose 5 3 = 10 by decide]
  norm_num

example : blockFails 5 (majorityFailure 5) 1 (fun i => decide (i.val < 2)) = false := by decide

example : blockFails 5 (majorityFailure 5) 1 (fun i => decide (i.val < 3)) = true := by decide

/-- A unary tree with a decoder that always succeeds has zero counting coefficient. -/
example : Tendsto (fun k => failureProb 1 1 (fun _ => false) k) atTop (𝓝 0) := by
  apply threshold_failure_tendsto_zero_general (t := 2) zero_le_one le_rfl (by decide)
  · simp
  · rw [show Nat.choose 1 3 = 0 by decide]
    norm_num

end Coelestis.QuantumInformation.Test
