import Coelestis.QuantumInformation.StabilizerRowEchelonSynthesis

/-! QI-125 tests for row-echelon support scheduling.

Two qubits with generators `X ⊗ I` and `I ⊗ X`; row `i` is reduced by a
Hadamard on qubit `i`, whose support `{i}` is disjoint from the other row's. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation
namespace StabilizerRowEchelonSynthesisTest

def gens (i : Fin 2) : ZMod 4 × (Fin 2 → Fin 4) := (0, fun q => if q = i then 1 else 0)
def circuits (i : Fin 2) : List (GkGate 2) := [GkGate.h i]

/-- Known answer: a Hadamard on qubit 0 maps `X ⊗ I` to `Z ⊗ I`. -/
example : gkCircuitUpdate (circuits 0) (gens 0) = (0, ![3, 0]) := by decide

/-- Witness: every hypothesis holds for the two-row schedule. -/
example : ∃ G : List (GkGate 2), G.length ≤ 2 * (5 * 2) ∧
    ∀ i, gkCircuitUpdate G (gens i) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) i 3) :=
  gk_multi_pauli_pivot_exists_of_row_echelon_support gens id circuits (fun i => {i})
    (by decide)
    (fun i => Finset.mem_singleton_self i)
    (fun _ _ hij => Finset.disjoint_singleton.mpr hij)
    (by decide)
    (fun i g hg => by
      rw [circuits, List.mem_singleton] at hg
      subst hg
      simp [gkGateQubits])
    (fun _ => by simp [circuits])

end StabilizerRowEchelonSynthesisTest
end Coelestis.QuantumInformation
