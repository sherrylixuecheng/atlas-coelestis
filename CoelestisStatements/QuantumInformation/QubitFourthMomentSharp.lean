import CoelestisStatements.QuantumInformation.QubitPauliSpectrumWitness

/-!
# QI-106 · Sharp one-qubit Pauli fourth moment

For a normalized spinor written as (a,b+ic) with a,b,c real, the three real
Bloch coordinates have squared sum one. The sum of their fourth powers is
at least 1/3 by a sum of squares. Including the identity Pauli component
gives the sharp fourth-moment value 4/3, attained by the equal-square
one-qubit witness.
-/

namespace Coelestis.QuantumInformation

/-- The full one-qubit Pauli fourth moment, including the identity. -/
noncomputable def qubitPauliFourthMoment (a b c : ℝ) : ℝ :=
  1 + (2 * a * b) ^ 4 + (2 * a * c) ^ 4 + (a ^ 2 - b ^ 2 - c ^ 2) ^ 4

/-- The sharp one-qubit lower bound holds for every normalized spinor. -/
theorem qubit_pauli_fourth_moment_lower {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    4 / 3 ≤ qubitPauliFourthMoment a b c := by
  sorry

/-- The one-qubit lower bound is attained by the equal-square Bloch spinor. -/
theorem qubit_pauli_fourth_moment_attained :
    ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ qubitPauliFourthMoment a b c = 4 / 3 := by
  sorry

end Coelestis.QuantumInformation
