import CoelestisStatements.QuantumInformation.StabilizerMultiPivotAssembly

/-!
# QI-125 · Pivot capacity invariant

An injective pivot schedule has at most one pivot per qubit, so the number of
rows is bounded by the number of qubits. Human route: Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

theorem gk_pivot_capacity {m n : ℕ} (pivots : Fin m → Fin n)
    (hinj : Function.Injective pivots) : m ≤ n := by
  sorry

theorem gk_pivot_ne_of_ne {m n : ℕ} (pivots : Fin m → Fin n)
    (hinj : Function.Injective pivots) {i j : Fin m} (hij : i ≠ j) :
    pivots i ≠ pivots j := by
  sorry

end Coelestis.QuantumInformation
