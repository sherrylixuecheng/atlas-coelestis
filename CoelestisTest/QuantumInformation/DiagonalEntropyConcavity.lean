import Coelestis.QuantumInformation.DiagonalEntropyConcavity

open Coelestis.QuantumInformation

example : Sᵥₙ (MState.ofClassical (ProbDistribution.constant false)) =
    Hₛ (ProbDistribution.constant false) :=
  von_neumann_entropy_of_classical (ProbDistribution.constant false)

example : Sᵥₙ (MState.ofClassical (ProbDistribution.constant false)) = 0 := by
  rw [von_neumann_entropy_of_classical, Hₛ_constant_eq_zero]
