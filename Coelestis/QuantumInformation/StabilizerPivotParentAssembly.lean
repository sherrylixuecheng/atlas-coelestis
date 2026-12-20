import Coelestis.QuantumInformation.StabilizerSinglePauliReduction
set_option autoImplicit false
namespace Coelestis.QuantumInformation
/-- Human reference: the stabilizer row-reduction gate synthesis follows the
Aaronson--Gottesman tableau algorithm, Phys. Rev. A 70 (2004), 052328,
https://doi.org/10.1103/PhysRevA.70.052328. -/
theorem stabilizer_parent_single_pauli_pivot {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4)
    (k : Fin n) (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G (z, p) = (z, fun j => if j = k then 3 else 0) :=
  gk_single_pauli_pivot p z k hk
end Coelestis.QuantumInformation
