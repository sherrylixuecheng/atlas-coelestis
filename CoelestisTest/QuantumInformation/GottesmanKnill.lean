import Coelestis.QuantumInformation.GottesmanKnill

/-!
# QI-25 · Tests for the Gottesman–Knill theorem

Known answers: `H X H† = Z` and `H Y H† = -Y` (one qubit), `S X S† = Y` (one qubit),
`CNOT (X ⊗ I) CNOT† = X ⊗ X` and `CNOT (X ⊗ Z) CNOT† = -Y ⊗ Y` (two qubits), obtained from the
matrix identity `gkGate_conj` and a decided classical update. Non-vacuity: `|0…0⟩` is a nonzero
vector stabilised by every `Z_i`; for the Bell circuit (`H` on qubit 0, then CNOT 0 → 1) the
tracking theorem gives that the output `(|00⟩ + |11⟩)/√2` is stabilised by `X ⊗ X` and `Z ⊗ Z`,
and measuring `Z ⊗ Z` on it is deterministic. Locality: the CNOT update leaves a third qubit alone.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Finset Matrix

/-- Known answer: `H X H† = Z`. -/
example : gkGateMat (GkGate.h (0 : Fin 1)) * gkPauliMat ((0 : ZMod 4), ![1]) *
    (gkGateMat (GkGate.h (0 : Fin 1)))ᴴ = gkPauliMat ((0 : ZMod 4), ![3]) := by
  rw [gkGate_conj]; congr 1; decide

/-- Known answer: `H Y H† = -Y` (phase exponent `2`). -/
example : gkGateMat (GkGate.h (0 : Fin 1)) * gkPauliMat ((0 : ZMod 4), ![2]) *
    (gkGateMat (GkGate.h (0 : Fin 1)))ᴴ = gkPauliMat ((2 : ZMod 4), ![2]) := by
  rw [gkGate_conj]; congr 1; decide

/-- Known answer: `S X S† = Y`. -/
example : gkGateMat (GkGate.s (0 : Fin 1)) * gkPauliMat ((0 : ZMod 4), ![1]) *
    (gkGateMat (GkGate.s (0 : Fin 1)))ᴴ = gkPauliMat ((0 : ZMod 4), ![2]) := by
  rw [gkGate_conj]; congr 1; decide

/-- Known answer: `CNOT (X ⊗ I) CNOT† = X ⊗ X`. -/
example : gkGateMat (GkGate.cnot (0 : Fin 2) 1 (by decide)) * gkPauliMat ((0 : ZMod 4), ![1, 0]) *
    (gkGateMat (GkGate.cnot (0 : Fin 2) 1 (by decide)))ᴴ = gkPauliMat ((0 : ZMod 4), ![1, 1]) := by
  rw [gkGate_conj]; congr 1; decide

/-- Known answer with a sign: `CNOT (X ⊗ Z) CNOT† = -Y ⊗ Y`. -/
example : gkGateMat (GkGate.cnot (0 : Fin 2) 1 (by decide)) * gkPauliMat ((0 : ZMod 4), ![1, 3]) *
    (gkGateMat (GkGate.cnot (0 : Fin 2) 1 (by decide)))ᴴ = gkPauliMat ((2 : ZMod 4), ![2, 2]) := by
  rw [gkGate_conj]; congr 1; decide

/-- Locality: CNOT on qubits 0, 1 leaves the label on qubit 2 unchanged. -/
example : (gkGateUpdate (GkGate.cnot (0 : Fin 3) 1 (by decide)) ((0 : ZMod 4), ![1, 3, 2])).2 2
    = 2 := by decide

/-- The all-zeros state `|0…0⟩`. -/
def gkZeroState (n : ℕ) : (Fin n → Fin 2) → ℂ := fun a => if a = 0 then 1 else 0

theorem gkZeroState_ne_zero (n : ℕ) : gkZeroState n ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [gkZeroState] at h0

/-- Non-vacuity: `|0…0⟩` is stabilised by `Z_i` for every qubit `i`. -/
theorem gkZeroState_stab {n : ℕ} (i : Fin n) :
    gkPauliMat ((0 : ZMod 4), Function.update (fun _ => (0 : Fin 4)) i 3) *ᵥ gkZeroState n =
      gkZeroState n := by
  have hphase : gkPhase 0 = 1 := by simp [gkPhase]
  ext a
  simp only [gkPauliMat, hphase, one_smul]
  simp only [Matrix.mulVec, dotProduct, gkZeroState, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true, gkPauliString, gkTensor, Matrix.of_apply, Pi.zero_apply]
  trans ∏ i' : Fin n, (if a i' = 0 then (1 : ℂ) else 0)
  · refine prod_congr rfl fun i' _ => ?_
    by_cases hi : i' = i
    · subst hi
      simp only [Function.update_self]
      generalize a i' = u
      fin_cases u <;> simp [gkSigma]
    · simp only [Function.update_of_ne hi]
      generalize a i' = u
      fin_cases u <;> simp [gkSigma]
  · rw [prod_boole]
    simp [funext_iff]

/-- The Bell circuit: `H` on qubit 0, then CNOT with control 0 and target 1. -/
def gkBellCircuit : List (GkGate 2) := [GkGate.h 0, GkGate.cnot 0 1 (by decide)]

/-- The input generators `Z_0`, `Z_1` of `|00⟩`. -/
def gkZGens : Fin 2 → ZMod 4 × (Fin 2 → Fin 4) :=
  fun i => ((0 : ZMod 4), Function.update (fun _ => (0 : Fin 4)) i 3)

/-- Classical update: `Z ⊗ I ↦ X ⊗ X` and `I ⊗ Z ↦ Z ⊗ Z`. -/
example : gkCircuitUpdate gkBellCircuit (gkZGens 0) = ((0 : ZMod 4), ![1, 1]) := by decide

example : gkCircuitUpdate gkBellCircuit (gkZGens 1) = ((0 : ZMod 4), ![3, 3]) := by decide

/-- Non-vacuity of tracking: the Bell state is stabilised by `X ⊗ X`. -/
example : gkPauliMat ((0 : ZMod 4), ![1, 1]) *ᵥ (gkCircuitMat gkBellCircuit *ᵥ gkZeroState 2) =
    gkCircuitMat gkBellCircuit *ᵥ gkZeroState 2 := by
  have h := gkStabilizer_tracking gkBellCircuit (gkZeroState 2) gkZGens
    (fun i => gkZeroState_stab i) 0
  have hu : gkCircuitUpdate gkBellCircuit (gkZGens 0) = ((0 : ZMod 4), ![1, 1]) := by decide
  rw [hu] at h
  exact h

/-- Non-vacuity of tracking and deterministic measurement: the Bell state is stabilised by
`Z ⊗ Z`, and the `-1` projector of `Z ⊗ Z` annihilates it. -/
example : gkPauliMat ((0 : ZMod 4), ![3, 3]) *ᵥ (gkCircuitMat gkBellCircuit *ᵥ gkZeroState 2) =
      gkCircuitMat gkBellCircuit *ᵥ gkZeroState 2 ∧
    ((1 / 2 : ℂ) • (1 - gkPauliMat ((0 : ZMod 4), ![3, 3]))) *ᵥ
      (gkCircuitMat gkBellCircuit *ᵥ gkZeroState 2) = 0 := by
  have h := gottesmanKnill gkBellCircuit (gkZeroState 2) gkZGens
    (fun i => gkZeroState_stab i) 1
  have hu : gkCircuitUpdate gkBellCircuit (gkZGens 1) = ((0 : ZMod 4), ![3, 3]) := by decide
  rw [hu] at h
  exact h

/-- The Bell output is nonzero (circuits are unitary), so the stabiliser claims are not vacuous. -/
example : gkCircuitMat gkBellCircuit *ᵥ gkZeroState 2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => (gkCircuitMat gkBellCircuit)ᴴ *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, gkCircuitMat_unitary, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  exact gkZeroState_ne_zero 2 h1

end Coelestis.QuantumInformation.Test
