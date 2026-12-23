import Coelestis.QuantumInformation.CnotUniversality

/-!
# Witnesses and known answers for CNOT + single-qubit universality

Non-vacuity: on two qubits the swap `twoLevelEmbed X 0 1` of the first two basis states is a
two-level unitary, so `twoLevel_mem_closure_cnotSingle` writes it as a gate product; the
identity is a unitary on one qubit (`n = 1 ≥ 1`), so `unitary_mem_closure_cnotSingle`
applies. Known answers: CNOT with control 0 and target 1 sends `|10⟩` to `|11⟩` and is a
gate of the set.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumInformation

open Coelestis.QuantumInformation Matrix

/-- Non-vacuity: a two-level unitary on `Fin (2 ^ 2)` (the Pauli `X` block on levels 0, 1). -/
private theorem swap01_twoLevel :
    IsTwoLevelUnitary (twoLevelEmbed !![0, 1; 1, 0] (0 : Fin (2 ^ 2)) 1) := by
  refine ⟨0, 1, by decide, !![0, 1; 1, 0], ?_, rfl⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]

/-- The two-level swap, read on the qubit basis, is a product of CNOTs and single-qubit
gates. -/
example : toQubitBasis 2 (twoLevelEmbed !![0, 1; 1, 0] (0 : Fin (2 ^ 2)) 1) ∈
    Submonoid.closure (cnotSingleGates 2) :=
  twoLevel_mem_closure_cnotSingle 2 _ swap01_twoLevel

/-- Non-vacuity of exact universality: the identity is a unitary on one qubit. -/
example : (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) ∈
    Submonoid.closure (cnotSingleGates 1) :=
  unitary_mem_closure_cnotSingle 1 le_rfl 1 (one_mem _)

/-- Known answer: CNOT (control 0, target 1) maps `|10⟩` to `|11⟩`. -/
example : gkCnot (0 : Fin 2) 1 ![1, 1] ![1, 0] = 1 := by
  simp [gkCnot, gkCnotFlip]
  decide

/-- Known answer: CNOT (control 0, target 1) has zero amplitude from `|10⟩` to `|10⟩`. -/
example : gkCnot (0 : Fin 2) 1 ![1, 0] ![1, 0] = 0 := by
  simp [gkCnot, gkCnotFlip]

/-- Known answer: reading the identity on the qubit basis gives the identity. -/
example : toQubitBasis 1 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) = 1 := by
  simp [toQubitBasis]

/-- CNOT with distinct control and target is in the gate set. -/
example : gkCnot (0 : Fin 2) 1 ∈ cnotSingleGates 2 :=
  Or.inr ⟨0, 1, by decide, rfl⟩

end CoelestisTest.QuantumInformation
