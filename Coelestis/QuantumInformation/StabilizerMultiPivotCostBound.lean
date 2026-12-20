import Coelestis.QuantumInformation.StabilizerMultiPivotAssembly

/-!
# QI-125 · Multi-generator pivot cost bound

If each independently supplied pivot circuit has the single-row linear cost bound,
the preservation assembly has the corresponding linear bound in the number of
generators.  The hypotheses keep pivot construction and preservation explicit.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- The concatenated multi-pivot circuit has total length at most `m * (5*n)`
when every row circuit satisfies the single-row five-gate-per-qubit bound. -/
theorem gk_multi_pauli_pivot_length_le
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hcost : ∀ i, (circuits i).length ≤ 5 * n) :
    let G := (List.finRange m).flatMap circuits
    G.length ≤ m * (5 * n) := by
  dsimp only
  have hlen := (gk_multi_pauli_pivot_assembly gens pivots circuits hstep hraw hpreserve).2
  rw [hlen]
  calc
    ∑ i, (circuits i).length ≤ ∑ _i : Fin m, 5 * n :=
      Finset.sum_le_sum (fun i _ => hcost i)
    _ = m * (5 * n) := by simp

end Coelestis.QuantumInformation
