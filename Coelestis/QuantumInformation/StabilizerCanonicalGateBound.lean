import Coelestis.QuantumInformation.StabilizerCanonicalSynthesis

/-!
# QI-125 · Canonical synthesis gate bound

This is the finite gate-count consequence of the Aaronson--Gottesman
canonical-rank plan.  Each successful rank step has its own Clifford witness,
and the concatenated canonical circuit has at most `n * (5*n)` gates.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

theorem CanonicalRankPlan.circuit_length_le {n : ℕ} (P : CanonicalRankPlan n) :
    P.circuit.length ≤ n * (5 * n) := by
  rw [P.circuit_length_eq_sum]
  calc
    (∑ i : Fin n, (P.gates i).length) ≤ ∑ _i : Fin n, (5 * n) := by
      exact Finset.sum_le_sum fun i hi => P.gate_step i
    _ = n * (5 * n) := by simp [Nat.mul_comm]

end Coelestis.QuantumInformation
