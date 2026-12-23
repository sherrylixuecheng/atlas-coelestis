import Coelestis.QuantumInformation.StabilizerCanonicalGateBound

/-! QI-125 tests for the canonical-synthesis gate bound.

A one-qubit rank plan: the initial row `Z` has X-rank 0, one Hadamard step
raises it to the full rank 1. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation
namespace StabilizerCanonicalGateBoundTest

/-- Witness: a one-qubit canonical rank plan with a single Hadamard stage. -/
def plan : CanonicalRankPlan 1 where
  stages _ := ⟨fun _ => false, fun _ => true⟩
  rank i := i.val
  rank_zero := by simp [xSupport]
  rank_step i := by simp
  rank_bound i := Nat.le_of_lt_succ i.isLt
  gates _ := [GkGate.h 0]
  gate_step _ := by decide

/-- The bound applied to the witness plan. -/
example : plan.circuit.length ≤ 1 * (5 * 1) := plan.circuit_length_le

/-- Known answer: the concatenated circuit has exactly one gate. -/
example : plan.circuit.length = 1 := by
  rw [CanonicalRankPlan.circuit_length_eq_sum]
  simp [plan]

end StabilizerCanonicalGateBoundTest
end Coelestis.QuantumInformation
