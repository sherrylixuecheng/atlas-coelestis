import Coelestis.QuantumInformation.StabilizerSinglePauliReduction
namespace Coelestis.QuantumInformation
set_option autoImplicit false
open scoped Matrix
/-- The single-row pivot reduction can be chosen as a unitary Clifford circuit. -/
theorem gk_single_pauli_pivot_unitary {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4)
    (k : Fin n) (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G (z, p) = (z, fun j => if j = k then 3 else 0) ∧
      (gkCircuitMat G)ᴴ * gkCircuitMat G = 1 := by
  obtain ⟨G, hlen, hred⟩ := gk_single_pauli_pivot p z k hk
  exact ⟨G, hlen, hred, gkCircuitMat_unitary G⟩
end Coelestis.QuantumInformation
