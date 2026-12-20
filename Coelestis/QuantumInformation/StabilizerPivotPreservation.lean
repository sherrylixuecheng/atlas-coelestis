import Coelestis.QuantumInformation.StabilizerMultiPivotExistence

/-!
# QI-125 · Automatic preservation for disjoint pivot gates

If a reduced row is identity away from its pivot and a Clifford gate acts only
away from that pivot, the gate fixes the row.  A circuit whose gates all avoid
the pivot therefore preserves the reduced row.  This supplies a concrete
sufficient condition for the preservation hypothesis in the parent synthesis
theorem.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

private theorem gk_single_pivot_row_apply {n : ℕ} (z : ZMod 4) (k i : Fin n)
    (hik : i ≠ k) : (Function.update (fun _ => (0 : Fin 4)) k 3) i = 0 := by
  simp [Function.update_of_ne hik]

/-- A gate supported away from the pivot fixes a single-pivot row. -/
theorem gk_gate_preserves_single_pivot {n : ℕ} (g : GkGate n)
    (z : ZMod 4) (k : Fin n) (hg : k ∉ gkGateQubits g) :
    gkGateUpdate g (z, Function.update (fun _ => (0 : Fin 4)) k 3) =
      (z, Function.update (fun _ => (0 : Fin 4)) k 3) := by
  cases g with
  | h j =>
      simp only [gkGateQubits, Finset.mem_singleton] at hg
      simp [gkGateUpdate, gkHRule, gkXBit, gkZBit,
        gkSignPhase, gkOfBits, Function.update_of_ne (Ne.symm hg)]
  | s j =>
      simp only [gkGateQubits, Finset.mem_singleton] at hg
      simp [gkGateUpdate, gkSRule, gkXBit, gkZBit,
        gkSignPhase, gkOfBits, Function.update_of_ne (Ne.symm hg)]
  | cnot j t hjt =>
      simp only [gkGateQubits, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      simp [gkGateUpdate, gkCnotRule, gkXBit, gkZBit,
        gkSignPhase, gkOfBits,
        Function.update_of_ne (Ne.symm hg.1), Function.update_of_ne (Ne.symm hg.2)]
      ext x
      by_cases hxk : x = k
      · subst x
        simp [Function.update_of_ne hg.1, Function.update_of_ne hg.2]
      · by_cases hxj : x = j
        · subst x
          simp [Function.update_of_ne (Ne.symm hg.1), hjt]
        · by_cases hxt : x = t
          · subst x
            simp [Function.update_of_ne (Ne.symm hg.2), hjt]
          · simp [Function.update_of_ne hxk, Function.update_of_ne hxj,
              Function.update_of_ne hxt]

/-- A circuit supported away from the pivot preserves its single-pivot row. -/
theorem gk_circuit_preserves_single_pivot {n : ℕ} (C : List (GkGate n))
    (z : ZMod 4) (k : Fin n)
    (hC : ∀ g ∈ C, k ∉ gkGateQubits g) :
    gkCircuitUpdate C (z, Function.update (fun _ => (0 : Fin 4)) k 3) =
      (z, Function.update (fun _ => (0 : Fin 4)) k 3) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
      rw [gkCircuitUpdate]
      rw [gk_gate_preserves_single_pivot g z k (hC g (List.mem_cons_self))]
      apply ih
      intro h hh
      exact hC h (List.mem_cons_of_mem g hh)

end Coelestis.QuantumInformation
