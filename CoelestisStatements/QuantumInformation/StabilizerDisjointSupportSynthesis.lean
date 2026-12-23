import CoelestisStatements.QuantumInformation.StabilizerPivotCapacity
set_option autoImplicit false
namespace Coelestis.QuantumInformation
theorem gk_multi_pauli_pivot_exists_of_disjoint_support
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hnonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0)
    (hstep : ∀ i, gkCircuitUpdate (circuits i) (gens i) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hdisjoint : ∀ i j g, i ≠ j → g ∈ circuits j → pivots i ∉ gkGateQubits g)
    (hcost : ∀ i, (circuits i).length ≤ 5 * n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by sorry
end Coelestis.QuantumInformation
