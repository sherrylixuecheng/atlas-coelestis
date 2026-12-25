import ComparatorChallenges.OneDIsingCorrelation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SM-38 (SM-09 statement) · Exact correlation of the open one-dimensional Ising chain

The upstream proposition describes a finite chain with at least one bond,
constant real nearest-neighbour coupling J, positive inverse temperature β,
free boundaries and zero external field. For any ordered pair of sites i ≤ j,
the Gibbs average of the spin product is tanh(βJ)^(j−i). For the same chain
with N bonds the partition function is 2 (2 cosh βJ)^N, and (log Z_N)/N tends to
log (2 cosh βJ), the exact zero-field free energy per bond (times −β).
External fields and periodic boundary conditions are outside the scope.
-/

namespace Coelestis.StatMech

open ComparatorChallenges.OneDIsingCorrelation
open Filter
open scoped BigOperators Topology

/-- Exact correlation for arbitrary ordered pairs of sites in the finite open, zero-field Ising chain (SM-38). -/
theorem ising_open_chain_correlation_decay : CorrelationDecay := by
  sorry

/-- Exact zero-field partition function of the open chain with `N` bonds (SM-38.2). -/
theorem ising_open_chain_partition (N : ℕ) (J β : ℝ) :
    ∑ σ : Fin (N + 1) → Bool, weight J β σ = 2 * (2 * Real.cosh (β * J)) ^ N := by
  sorry

/-- Exact zero-field free energy per bond: `(log Z_N) / N → log (2 cosh βJ)` (SM-38.3). -/
theorem ising_open_chain_free_energy (J β : ℝ) :
    Tendsto (fun N : ℕ => Real.log (∑ σ : Fin (N + 1) → Bool, weight J β σ) / N) atTop
      (𝓝 (Real.log (2 * Real.cosh (β * J)))) := by
  sorry

end Coelestis.StatMech
