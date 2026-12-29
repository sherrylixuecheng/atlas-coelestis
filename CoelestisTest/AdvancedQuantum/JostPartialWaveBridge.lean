import Coelestis.AdvancedQuantum.JostPartialWaveBridge

/-!
# Tests for `JostPartialWaveBridge`

1. Known answer: for `V = 0` the explicit `ℓ = 1` Jost function is identically `-1`, for every `k`
   (obtained through the bridge from the general integral representation QA-07.16; the round-7
   test only had `‖k‖ ≥ 1, Im k ≥ 0`).
2. Consistency: `jostFunction1_levinson_unconditional` and QA-07.20 at `ℓ = 1` count the same set of zeros.
-/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum.JostPartialWaveBridgeTest

open Coelestis.AdvancedQuantum

/-- For `V = 0` the `ℓ = 1` Jost function is `-1` at every `k`. -/
lemma free_jost1 (k : ℂ) : jostFunction1 1 (fun _ => 0) k = -1 := by
  rw [← jostFunctionL_one,
    jostFunctionL_eq_neg_one_sub_integral 1 1 (fun _ => 0) one_pos continuousOn_const k]
  simp

/-- The zero sets counted by `jostFunction1_levinson_unconditional` (`jostFunction1`) and QA-07.20 at `ℓ = 1` (`jostFunctionL 1`)
coincide. -/
example (R : ℝ) (V : ℝ → ℂ) :
    {k : ℂ | 0 ≤ k.im ∧ jostFunctionL 1 R V k = 0} =
      {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} := by
  simp only [jostFunctionL_one]

end Coelestis.AdvancedQuantum.JostPartialWaveBridgeTest
