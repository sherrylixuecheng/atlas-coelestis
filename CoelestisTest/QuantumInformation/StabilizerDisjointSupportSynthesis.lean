import Coelestis.QuantumInformation.StabilizerDisjointSupportSynthesis

/-! QI-125 · Tests for disjoint-support multi-generator synthesis.

Two qubits, two generators: `X ⊗ I` with pivot `0`, reduced by a Hadamard on
qubit `0`, and `I ⊗ Z` with pivot `1`, already reduced (empty circuit).  The
Hadamard on qubit `0` avoids the other pivot `1`, so every hypothesis holds.
Pauli labels: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumInformation

open Coelestis.QuantumInformation

/-- Generators `X ⊗ I` and `I ⊗ Z`, both with phase exponent `0`. -/
private def testGens : Fin 2 → ZMod 4 × (Fin 2 → Fin 4) :=
  ![((0 : ZMod 4), ![1, 0]), ((0 : ZMod 4), ![0, 3])]

private def testPivots : Fin 2 → Fin 2 := ![0, 1]

private def testCircuits : Fin 2 → List (GkGate 2) := ![[GkGate.h 0], []]

/-- Non-vacuity: a two-generator synthesis with all hypotheses discharged. -/
example :
    ∃ G : List (GkGate 2), G.length ≤ 2 * (5 * 2) ∧
      ∀ i, gkCircuitUpdate G (testGens i) =
        ((testGens i).1, Function.update (fun _ => (0 : Fin 4)) (testPivots i) 3) := by
  apply gk_multi_pauli_pivot_exists_of_disjoint_support testGens testPivots testCircuits
  · intro i
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · decide
  · decide
  · intro i j g hij hg
    fin_cases i <;> fin_cases j <;>
      simp_all [testCircuits, testPivots, gkGateQubits]
  · decide

/-- Known answer: the Hadamard rule sends `X` to `Z` with no sign. -/
example : gkHRule 1 = (false, 3) := by decide

/-- Known answer: a Hadamard on qubit `0` maps `X ⊗ I` to `Z ⊗ I`. -/
example : gkGateUpdate (GkGate.h (0 : Fin 2)) ((0 : ZMod 4), ![1, 0]) =
    ((0 : ZMod 4), ![3, 0]) := by decide

/-- Known answer: the qubit support of a CNOT is its control and target. -/
example : gkGateQubits (GkGate.cnot (0 : Fin 2) 1 (by decide)) = {0, 1} := rfl

end CoelestisTest.QuantumInformation
