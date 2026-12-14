import FQChem.StatePrep.PerturbationTheory.CoupledCluster

/-!
# CR-09 · Exact termination of the BCH conjugation expansion

For finite square complex matrices, put `ad_T(X) = XT - TX`. If
`ad_T^(k+1)(H) = 0`, the coupled-cluster similarity transform
`exp(-T) H exp(T)` is exactly the sum of the iterated commutators through degree
`k`, with coefficients `1/n!`. The proof identifies the conjugation with the
exponential of the bounded commutator operator and drops the zero terms.
The vanishing criterion is a hypothesis. Its derivation at `k = 4` for a
two-body Hamiltonian and an excitation-only cluster operator is outside this statement.
-/

namespace Coelestis.Correlation

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Iteration of the right commutator `X ↦ XT - TX`, starting from `H`. -/
def bchCommutatorIterate {A : Type*} [NonUnitalNonAssocRing A] (H T : A) : ℕ → A
  | 0 => H
  | n + 1 => bchCommutatorIterate H T n * T - T * bchCommutatorIterate H T n

/-- The similarity transform equals the finite BCH conjugation sum when the next
iterated commutator vanishes. -/
theorem bch_termination (H T : Matrix ι ι ℂ) (k : ℕ)
    (hVanish : bchCommutatorIterate H T (k + 1) = 0) :
    FQChem.VariationalMethods.transformed H T =
      ∑ n ∈ Finset.range (k + 1), ((Nat.factorial n : ℝ)⁻¹) • bchCommutatorIterate H T n := by
  sorry

end Coelestis.Correlation
