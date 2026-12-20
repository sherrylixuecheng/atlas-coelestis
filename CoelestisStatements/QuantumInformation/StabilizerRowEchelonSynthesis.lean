import CoelestisStatements.QuantumInformation.StabilizerDisjointSupportSynthesis
set_option autoImplicit false
namespace Coelestis.QuantumInformation
theorem gk_multi_pauli_pivot_exists_of_row_echelon_support
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (active : Fin m → Finset (Fin n))
    (hnonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0)
    (hpiv : ∀ i, pivots i ∈ active i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (active i) (active j))
    (hstep : ∀ i, gkCircuitUpdate (circuits i) (gens i) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hsupport : ∀ i g, g ∈ circuits i → gkGateQubits g ⊆ active i)
    (hcost : ∀ i, (circuits i).length ≤ 5 * n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by sorry
end Coelestis.QuantumInformation
