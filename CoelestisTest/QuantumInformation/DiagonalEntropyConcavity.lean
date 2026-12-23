import Coelestis.QuantumInformation.DiagonalEntropyConcavity

open Coelestis.QuantumInformation

example : Sᵥₙ (MState.ofClassical (ProbDistribution.constant false)) =
    Hₛ (ProbDistribution.constant false) :=
  von_neumann_entropy_of_classical (ProbDistribution.constant false)

example : Sᵥₙ (MState.ofClassical (ProbDistribution.constant false)) = 0 := by
  rw [von_neumann_entropy_of_classical, Hₛ_constant_eq_zero]

/-- Known answer: the maximally mixed qutrit has entropy `log 3`. -/
example : Sᵥₙ (MState.ofClassical (ProbDistribution.uniform (α := Fin 3))) = Real.log 3 := by
  rw [von_neumann_entropy_of_classical, Hₛ_uniform]
  simp

/-- Concavity applied to two different diagonal states, the pure state `|0⟩⟨0|` and
the maximally mixed qutrit. -/
example (t : Prob) :
    (t : ℝ) * Sᵥₙ (MState.ofClassical (ProbDistribution.constant (0 : Fin 3))) +
        ((1 - t : Prob) : ℝ) * Sᵥₙ (MState.ofClassical (ProbDistribution.uniform (α := Fin 3)))
      ≤ Sᵥₙ (MState.ofClassical (t[ProbDistribution.constant (0 : Fin 3) ↔
          ProbDistribution.uniform (α := Fin 3)])) :=
  diagonal_entropy_concavity _ _ t
