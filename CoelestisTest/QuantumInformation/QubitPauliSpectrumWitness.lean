import Coelestis.QuantumInformation.QubitPauliSpectrumWitness

/-!
# QI-105 · Tests for the equimodular squared Pauli spectrum of one qubit

The theorem is an existence statement with no hypotheses, and the module has no public
definitions; the tests therefore check consequences of the witness it provides.

* The three squared Bloch coordinates of the spinor `(a, b + i c)` add up to `1`, as they must for
  a pure qubit state (`(2ab)² + (2ac)² + (a² − b² − c²)² = (a² + b² + c²)² = 1`).
* The witness is genuinely complex: `a`, `b` and `c` are all nonzero, so the state is not a basis
  state of any of the three Pauli operators.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumInformation

open Coelestis.QuantumInformation

example : ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ (2 * a * b) ^ 2 = 1 / 3 := by
  obtain ⟨a, b, c, h, hx, _, _⟩ := qubit_equal_squared_pauli_witness
  exact ⟨a, b, c, h, hx⟩

/-- Known answer: the squared Bloch coordinates of the witness sum to `1` (a pure state). -/
example : ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
    (2 * a * b) ^ 2 + (2 * a * c) ^ 2 + (a ^ 2 - b ^ 2 - c ^ 2) ^ 2 = 1 := by
  obtain ⟨a, b, c, h, hx, hy, hz⟩ := qubit_equal_squared_pauli_witness
  refine ⟨a, b, c, h, ?_⟩
  rw [hx, hy, hz]
  norm_num

/-- The witness has all three spinor coordinates nonzero. -/
example : ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  obtain ⟨a, b, c, h, hx, hy, _⟩ := qubit_equal_squared_pauli_witness
  refine ⟨a, b, c, h, ?_, ?_, ?_⟩
  · rintro rfl
    norm_num at hx
  · rintro rfl
    norm_num at hx
  · rintro rfl
    norm_num at hy

end CoelestisTest.QuantumInformation
