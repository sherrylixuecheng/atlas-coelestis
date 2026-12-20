import Coelestis.QuantumInformation.StabilizerMultiPivotAssembly

/-!
# QI-125 · Pivot capacity invariant

A simultaneous pivot assembly with distinct pivot sites cannot contain more
independent pivot rows than physical qubits.  This finite-capacity lemma is the
cardinality invariant used by recursive tableau synthesis.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- An injective choice of pivot qubit for each generator bounds the number of
    generators by the number of qubits. -/
theorem gk_pivot_capacity {m n : ℕ} (pivots : Fin m → Fin n)
    (hinj : Function.Injective pivots) : m ≤ n := by
  simpa using Fintype.card_le_of_injective pivots hinj

/-- A pivot schedule carrying distinct sites has no repeated pivot among any
    two selected generator indices. -/
theorem gk_pivot_ne_of_ne {m n : ℕ} (pivots : Fin m → Fin n)
    (hinj : Function.Injective pivots) {i j : Fin m} (hij : i ≠ j) :
    pivots i ≠ pivots j := by
  intro h
  exact hij (hinj h)

end Coelestis.QuantumInformation
