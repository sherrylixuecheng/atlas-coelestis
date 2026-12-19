import CoelestisStatements.QuantumInformation.GottesmanKnill

/-!
# QI-25 · Circuit propagation cost for a supplied stabilizer tableau

Count one phase slot and each addressed Pauli site per generator per gate.
The functional evaluator returns the actual updated generators and their slot count.
The bound is in a random-access slot model, not Lean evaluation time. It does not
include sampling arbitrary measurements, updating the post-measurement state,
or finding the initial generators.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

variable {n m : ℕ}

/-- Propagate the generators in gate order, accumulating the number of addressed slots. -/
def gkCountedPropagation :
    List (GkGate n) → (Fin m → ZMod 4 × (Fin n → Fin 4)) →
    (Fin m → ZMod 4 × (Fin n → Fin 4)) × ℕ
  | [], rows => (rows, 0)
  | g :: gs, rows =>
    let rest := gkCountedPropagation gs (fun j => gkGateUpdate g (rows j))
    (rest.1, m * (1 + (gkGateQubits g).card) + rest.2)

/-- The evaluator agrees with conjugation tracking and charges at most three slots per row per gate. -/
theorem gkCountedPropagation_spec (C : List (GkGate n))
    (rows : Fin m → ZMod 4 × (Fin n → Fin 4)) :
    (∀ j, (gkCountedPropagation C rows).1 j = gkCircuitUpdate C (rows j)) ∧
    (gkCountedPropagation C rows).2 ≤ 3 * m * C.length := by
  sorry

end Coelestis.QuantumInformation
