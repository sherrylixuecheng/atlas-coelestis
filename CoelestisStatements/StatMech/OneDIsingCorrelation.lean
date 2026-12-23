import ComparatorChallenges.OneDIsingCorrelation

/-!
# SM-38 (SM-09 statement) · Exact correlation of the open one-dimensional Ising chain

The upstream proposition describes a finite chain with at least one bond,
constant real nearest-neighbour coupling J, positive inverse temperature β,
free boundaries and zero external field. For any ordered pair of sites i ≤ j,
the Gibbs average of the spin product is tanh(βJ)^(j−i). External fields,
periodic boundary conditions and infinite-volume limits are outside the scope.
-/

namespace Coelestis.StatMech

open ComparatorChallenges.OneDIsingCorrelation

/-- Exact correlation for arbitrary ordered pairs of sites in the finite open, zero-field Ising chain (SM-38). -/
theorem ising_open_chain_correlation_decay : CorrelationDecay := by
  sorry

end Coelestis.StatMech
