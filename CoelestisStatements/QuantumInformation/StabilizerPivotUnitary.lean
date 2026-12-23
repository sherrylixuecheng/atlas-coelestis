import Mathlib
import CoelestisStatements.QuantumInformation.GottesmanKnill
set_option autoImplicit false
namespace Coelestis.QuantumInformation
open scoped Matrix
theorem gk_single_pauli_pivot_unitary {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4)
    (k : Fin n) (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G (z, p) = (z, fun j => if j = k then 3 else 0) ∧
      (gkCircuitMat G)ᴴ * gkCircuitMat G = 1 := by sorry
end Coelestis.QuantumInformation
