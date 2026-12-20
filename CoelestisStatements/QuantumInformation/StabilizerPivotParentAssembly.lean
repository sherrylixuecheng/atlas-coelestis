import CoelestisStatements.QuantumInformation.StabilizerSinglePauliReduction
import Mathlib
set_option autoImplicit false
namespace Coelestis.QuantumInformation
theorem stabilizer_parent_single_pauli_pivot {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4)
    (k : Fin n) (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G (z, p) = (z, fun j => if j = k then 3 else 0) := by
  exact gk_single_pauli_pivot p z k hk
end Coelestis.QuantumInformation
