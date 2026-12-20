import Coelestis.QuantumInformation.StabilizerCanonicalSynthesis
import Coelestis.QuantumInformation.StabilizerCanonicalGateBound

/-!
# QI-125 · Canonical rank-plan assembly

An explicit finite canonical rank plan reaches full X rank and has a quadratic
gate-count bound.  This assembles the finite termination and cost conclusions
used in the Gottesman--Knill tableau route; the construction of such a plan
from an arbitrary tableau remains separate.  Human route: Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

theorem CanonicalRankPlan.full_rank_and_gate_bound {n : ℕ}
    (P : CanonicalRankPlan n) :
    P.rank ⟨n - P.rank 0, by omega⟩ = n ∧
      P.circuit.length ≤ n * (5 * n) := by
  exact ⟨P.final_full_rank, P.circuit_length_le⟩

end Coelestis.QuantumInformation
