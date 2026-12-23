import Coelestis.QuantumInformation.StabilizerTableauSynthesis

/-! # QI-137 tests

A concrete two-qubit tableau `⟨X₀, X₁⟩` with row circuits `[H 0]` and `[H 1]` and active
supports `{0}`, `{1}` discharges every field of `GkTableau`; `GkTableau.synthesize` and its
capacity/injectivity corollaries are applied to it, and the concatenated circuit `[H 0, H 1]`
is checked to send both rows to their signed-Z pivot forms. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumInformation.StabilizerTableauSynthesis

open Coelestis.QuantumInformation

/-- The tableau of `X ⊗ I` and `I ⊗ X` (label `1` is `X`, label `3` is `Z`). -/
private def twoX : GkTableau 2 2 where
  gens := ![(0, ![1, 0]), (0, ![0, 1])]
  pivots := ![0, 1]
  circuits := ![[GkGate.h 0], [GkGate.h 1]]
  active := ![{0}, {1}]
  nonzero := by decide
  pivot_mem := by decide
  disjoint := by decide
  step := by decide
  rawPreserve := by decide
  support := by
    intro i g hg
    fin_cases i <;> simp at hg <;> subst hg <;> decide
  cost := by decide

/-- Headline theorem (QI-137.1) on the concrete tableau. -/
example :
    ∃ G : List (GkGate 2), G.length ≤ 2 * (5 * 2) ∧
      ∀ i, gkCircuitUpdate G (twoX.gens i) =
        ((twoX.gens i).1, Function.update (fun _ => (0 : Fin 4)) (twoX.pivots i) 3) :=
  twoX.synthesize

example :
    ∃ G : List (GkGate 2), G.length ≤ 2 * (5 * 2) ∧
      (∀ i, gkCircuitUpdate G (twoX.gens i) =
        ((twoX.gens i).1, Function.update (fun _ => (0 : Fin 4)) (twoX.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (twoX.gens i)) :=
  twoX.synthesize_capacity_rows_injective

example : Function.Injective twoX.pivots := twoX.pivots_injective

/-- Known answer: `H` sends `X` to `Z` with no sign. -/
example : gkCircuitUpdate [GkGate.h (0 : Fin 1)] (0, ![1]) = (0, ![3]) := by decide

/-- Known answer: the concatenated circuit `[H 0, H 1]` reduces both rows to their pivots. -/
example : ∀ i, gkCircuitUpdate [GkGate.h 0, GkGate.h 1] (twoX.gens i) =
    ((twoX.gens i).1, Function.update (fun _ => (0 : Fin 4)) (twoX.pivots i) 3) := by
  decide

/-- Known answer: `H` sends `Y` to `-Y` (phase exponent `2`). -/
example : gkCircuitUpdate [GkGate.h (0 : Fin 1)] (0, ![2]) = (2, ![2]) := by decide

end CoelestisTest.QuantumInformation.StabilizerTableauSynthesis

/-!
## Tests for QI-125 tableau reduction

Known answers for the binary symplectic data, and a non-vacuity witness: the Bell-pair
generators `XX`, `ZZ` on two qubits commute, are independent, and are reduced to Z-type strings.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Known answer: `Y` carries both binary bits. -/
example : gkBits (![2] : Fin 1 → Fin 4) 0 = (1, 1) := by decide

/-- Known answer: `X` and `Z` on one qubit anticommute, so their symplectic product is `1`. -/
example : gkSymp (gkBits (![1] : Fin 1 → Fin 4)) (gkBits ![3]) = 1 := by
  rw [gkSymp, Fin.sum_univ_one]
  decide

/-- Known answer: the single `Z` on qubit `1` of two qubits. -/
example : gkZVec (1 : Fin 2) 1 = (0, 1) ∧ gkZVec (1 : Fin 2) 0 = 0 := by decide

/-- Bell-pair stabilizer generators `XX` and `ZZ`. -/
private def bellGens : Fin 2 → ZMod 4 × (Fin 2 → Fin 4) :=
  ![((0 : ZMod 4), ![1, 1]), ((0 : ZMod 4), ![3, 3])]

private theorem bell_comm :
    ∀ i j, gkSymp (gkBits (bellGens i).2) (gkBits (bellGens j).2) = 0 := by
  simp only [gkSymp, Fin.sum_univ_two]
  decide

private theorem bell_indep : LinearIndependent (ZMod 2) fun i => gkBits (bellGens i).2 := by
  have h : (fun i => gkBits (bellGens i).2) = ![gkBits ![1, 1], gkBits ![3, 3]] := by
    funext i
    fin_cases i <;> rfl
  rw [h, LinearIndependent.pair_iff]
  decide

/-- Known answer: `CNOT(0→1)` then `H(0)` sends `XX` to `Z ⊗ I`. -/
example : (gkCircuitUpdate [GkGate.cnot 0 1 (by decide), GkGate.h 0] (bellGens 0)).2 =
    ![3, 0] := by
  decide

/-- Non-vacuity: the Bell generators meet all hypotheses of the square reduction theorem. -/
example : ∃ C : List (GkGate 2), C.length ≤ 2 * (5 * 2) ∧
    (∀ i j, (gkCircuitUpdate C (bellGens i)).2 j = 0 ∨
      (gkCircuitUpdate C (bellGens i)).2 j = 3) ∧
    ∀ k : Fin 2, gkZVec k ∈
      Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (bellGens i)).2) :=
  gk_tableau_reduction_square bellGens bell_comm bell_indep

end Coelestis.QuantumInformation
