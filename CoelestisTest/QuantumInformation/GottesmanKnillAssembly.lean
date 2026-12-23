import Coelestis.QuantumInformation.GottesmanKnillAssembly

/-!
# Tests for QI-25 · Gottesman–Knill for Clifford-prepared inputs (assembly)

1. **Witness.** One qubit, basis input `|1⟩`, empty preparation `Q`, circuit `P = H`, and one
   measurement of `+X` with coin `false`: the hypotheses-free statement instantiates, giving an
   outcome list of length one and the operation-count bound.
2. **Known answer.** `H|1⟩ = |−⟩`, so measuring `+X` gives outcome `true` (eigenvalue `-1`)
   deterministically; the simulator returns `[true]` and charges 22 operations, within the bound
   `1 · (9 (4 + 0 + 1) + 2 · 1 · 2) = 49`.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation.AssemblyTest

open Coelestis.QuantumInformation

/-- The test run: `|1⟩`, `Q = []`, `P = [H]`, measure `+X`. -/
private def testRun : List Bool × List (GkWord 1) × ℕ :=
  gkRun (gkDecoder (gkBasisPrep (fun _ : Fin 1 => (1 : Fin 2)) ++ ([] ++ [GkGate.h 0]))) []
    [((false, fun _ => (1 : Fin 4)), false)]

/-- Test 1: the theorem instantiates; one outcome, count within the bound. -/
example : testRun.1.length = 1 ∧ testRun.2.2 ≤ 1 * (9 * (4 * 1 + 0 + 1) + 2 * 1 * (1 + 1)) :=
  ⟨(gottesmanKnill_cliffordPrepared (fun _ : Fin 1 => (1 : Fin 2)) [] [GkGate.h 0]
      [((false, fun _ => (1 : Fin 4)), false)]).1,
    (gottesmanKnill_cliffordPrepared (fun _ : Fin 1 => (1 : Fin 2)) [] [GkGate.h 0]
      [((false, fun _ => (1 : Fin 4)), false)]).2.1⟩

/-- Test 2: known answer, `X` on `|−⟩` gives `-1` (encoded `true`). -/
example : testRun.1 = [true] := by decide

/-- Test 2: known answer for the operation count. -/
example : testRun.2.2 = 22 := by decide

end Coelestis.QuantumInformation.AssemblyTest
