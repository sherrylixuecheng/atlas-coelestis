import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QI-105 · One-qubit realization of the equimodular squared Pauli spectrum

Use a normalized spinor (a,b+ic) with a,b,c real. The Bloch coordinates are
(2ab,2ac,a²−b²−c²). Setting a²=(1+1/√3)/2 and b²=c²=(1−1/√3)/4 gives
a physical spinor whose three squared coordinates are all 1/3. This is a
realization of the one-qubit exception beyond the imported integer table.
-/

namespace Coelestis.QuantumInformation

/-- Squared Pauli expectations of a normalized spinor (a, b + i c). -/
theorem qubit_equal_squared_pauli_witness :
    ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      (2 * a * b) ^ 2 = 1 / 3 ∧ (2 * a * c) ^ 2 = 1 / 3 ∧
      (a ^ 2 - b ^ 2 - c ^ 2) ^ 2 = 1 / 3 := by
  sorry

end Coelestis.QuantumInformation
