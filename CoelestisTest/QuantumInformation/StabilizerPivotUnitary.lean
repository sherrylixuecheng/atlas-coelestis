import Coelestis.QuantumInformation.StabilizerPivotUnitary

/-! QI-125 tests for the unitary single-Pauli pivot reduction. -/

set_option autoImplicit false
open scoped Matrix
namespace Coelestis.QuantumInformation

/-- Known answer: one Hadamard maps `X` to `Z` with no sign. -/
example : gkCircuitUpdate [GkGate.h (0 : Fin 1)] ((0 : ZMod 4), fun _ => (1 : Fin 4)) =
    (0, fun j => if j = 0 then 3 else 0) := by
  decide

/-- Witness: the pivot hypothesis holds for `X` on one qubit. -/
example : ∃ G : List (GkGate 1), G.length ≤ 5 * 1 ∧
    gkCircuitUpdate G ((0 : ZMod 4), fun _ => (1 : Fin 4)) =
      (0, fun j => if j = 0 then 3 else 0) ∧
    (gkCircuitMat G)ᴴ * gkCircuitMat G = 1 :=
  gk_single_pauli_pivot_unitary (fun _ => 1) 0 0 (by decide)

end Coelestis.QuantumInformation
