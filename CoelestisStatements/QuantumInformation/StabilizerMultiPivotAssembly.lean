import CoelestisStatements.QuantumInformation.StabilizerSinglePauliReduction

/-!
# QI-125 · Conditional multi-generator pivot assembly

This module assembles independently supplied single-row pivot circuits.  The
preservation hypotheses are explicit: a later circuit must fix every earlier
pivot row.  Under those hypotheses, the concatenation reduces all generators
simultaneously and its gate count is the sum of the row costs.  Constructing
pivots and proving preservation for an arbitrary stabilizer tableau remain
separate algorithmic steps.
Human route: Gottesman--Knill tableau reduction, Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

private theorem gk_multi_append {n : ℕ} (A B : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitUpdate (A ++ B) x = gkCircuitUpdate B (gkCircuitUpdate A x) := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => exact ih (gkGateUpdate a x)

/-- Concatenate row-pivot circuits when later circuits preserve earlier pivots. -/
theorem gk_multi_pauli_pivot_assembly {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)) :
    let G := (List.finRange m).flatMap circuits
    (∀ i, gkCircuitUpdate G (gens i) =
      ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)) ∧
      G.length = ∑ i, (circuits i).length := by
  sorry

end Coelestis.QuantumInformation

namespace Coelestis.QuantumInformation

/-- Uniform row-cost bound for simultaneous multi-generator tableau assembly. -/
theorem gk_multi_pauli_pivot_assembly_length_le {m n b : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3))
    (hcost : ∀ i, (circuits i).length ≤ b) :
    let G := (List.finRange m).flatMap circuits
    (∀ i, gkCircuitUpdate G (gens i) =
      ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)) ∧
      G.length ≤ m * b := by
  sorry

end Coelestis.QuantumInformation
