import CoelestisStatements.QuantumInformation.StabilizerCanonicalGateBound

/-!
# QI-125 · Canonical rank-plan assembly

Under an explicit finite canonical rank plan, the final stage reaches full
rank and the concatenated circuit has at most `n * (5*n)` gates. Human route:
Gottesman (1998), https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

theorem CanonicalRankPlan.full_rank_and_gate_bound {n : ℕ}
    (P : CanonicalRankPlan n) :
    P.rank ⟨n - P.rank 0, by omega⟩ = n ∧
      P.circuit.length ≤ n * (5 * n) := by
  sorry

end Coelestis.QuantumInformation
