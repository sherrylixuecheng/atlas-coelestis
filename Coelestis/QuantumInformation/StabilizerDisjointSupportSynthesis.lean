import Coelestis.QuantumInformation.StabilizerPivotPreservation

/-!
# QI-125 · Multi-generator synthesis with disjoint pivot support

A parent-level finite synthesis theorem in the explicit disjoint-support regime.
Each supplied row circuit reduces one generator to its pivot row, and every gate
of a circuit for row `j` avoids the pivot of every other row.  The latter
condition discharges the preservation obligations by the single-pivot gate
lemma, so the simultaneous reduction theorem no longer takes preservation as a
black-box hypothesis.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Simultaneous multi-generator synthesis when each row circuit avoids all
other selected pivots. -/
theorem gk_multi_pauli_pivot_exists_of_disjoint_support
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hnonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0)
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hdisjoint : ∀ i j g, i ≠ j → g ∈ circuits j →
      pivots i ∉ gkGateQubits g)
    (hcost : ∀ i, (circuits i).length ≤ 5 * n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by
  have hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by
    intro i j hij
    apply gk_circuit_preserves_single_pivot
    intro g hg
    exact hdisjoint i j g hij hg
  let G := (List.finRange m).flatMap circuits
  have ha := gk_multi_pauli_pivot_assembly gens pivots circuits hstep hraw hpreserve
  have hc : G.length ≤ m * (5 * n) := by
    rw [show G = (List.finRange m).flatMap circuits from rfl]
    simp only [List.length_flatMap]
    calc
      ∑ i, (circuits i).length ≤ ∑ _i : Fin m, (5 * n) := by
        exact Finset.sum_le_sum (fun i _ => hcost i)
      _ = m * (5 * n) := by simp
  exact ⟨G, hc, ha.1⟩

end Coelestis.QuantumInformation
