import CoelestisStatements.QuantumInformation.GottesmanKnill
import Mathlib

/-!
# QI-136 · A linear-size Clifford reduction of a Pauli row (part of QI-25)

Convert each nonidentity local Pauli to Z without changing the global
phase. Then choose one supported pivot and use each remaining supported
site as a CNOT control with the pivot as target. This clears the control
Z while preserving the pivot Z. The circuit has at most five gates per
qubit and reduces a supplied Pauli row to a single signed Z. Reduction
of all commuting independent rows while preserving prior pivots and
the full stabilizer synthesis complexity remain separate.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

/-- Local Pauli normalization with no sign change, including the Y case. -/
def gkDiagonalSite {n : ℕ} (j : Fin n) (a : Fin 4) : List (GkGate n) :=
  if a = 1 then [.h j] else if a = 2 then [.s j, .s j, .s j, .h j] else []

/-- One normalizing block preserves the phase and acts on a single coordinate. -/
theorem gk_diagonal_site_update {n : ℕ} (j : Fin n) (z : ZMod 4) (p : Fin n → Fin 4) :
    gkCircuitUpdate (gkDiagonalSite j (p j)) (z, p) =
      (z, Function.update p j (if p j = 0 then 0 else 3)) := by
  sorry

/-- The normalizing circuit transforms any phased Pauli to a diagonal Pauli. -/
theorem gk_diagonal_pauli_row {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4) :
    let G := (List.finRange n).flatMap fun j => gkDiagonalSite j (p j)
    gkCircuitUpdate G (z, p) = (z, fun j => if p j = 0 then 0 else 3) ∧
      G.length ≤ 4 * n := by
  sorry

/-- A CNOT clears a Z at its control when the target also carries Z. -/
theorem gk_clear_Z_control {n : ℕ} (j k : Fin n) (hjk : j ≠ k)
    (p : Fin n → Fin 4) (z : ZMod 4) (hj : p j = 3) (hk : p k = 3) :
    gkGateUpdate (.cnot j k hjk) (z, p) = (z, Function.update p j 0) := by
  sorry

/-- A single control-to-pivot clearing gate, omitting coincident sites. -/
def gkPivotGate {n : ℕ} (pivot j : Fin n) : List (GkGate n) :=
  if h : j ≠ pivot then [.cnot j pivot h] else []

/-- Any nonidentity phased Pauli row can be reduced to a chosen supported Z pivot. -/
theorem gk_single_pauli_pivot {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4)
    (k : Fin n) (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G (z, p) = (z, fun j => if j = k then 3 else 0) := by
  sorry

end Coelestis.QuantumInformation
