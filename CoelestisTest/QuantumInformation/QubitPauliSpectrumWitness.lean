import Coelestis.QuantumInformation.QubitPauliSpectrumWitness

open Coelestis.QuantumInformation

example : ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ (2 * a * b) ^ 2 = 1 / 3 := by
  obtain ⟨a, b, c, h, hx, _, _⟩ := qubit_equal_squared_pauli_witness
  exact ⟨a, b, c, h, hx⟩
