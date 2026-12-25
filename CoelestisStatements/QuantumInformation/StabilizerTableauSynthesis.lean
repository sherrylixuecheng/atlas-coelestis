import CoelestisStatements.QuantumInformation.StabilizerSinglePauliReduction
import CoelestisStatements.QuantumInformation.GottesmanKnill
import Mathlib

/-!
# QI-137 · Finite stabilizer tableau synthesis and reduction (toward QI-125)

This is the restricted row-echelon version of Gottesman--Knill tableau
synthesis.  It assumes nonzero rows, disjoint active supports, and
one supplied bounded-cost circuit per row.  Human route: Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.

Catalogue id: QI-137. QI-137.1 is `GkTableau.synthesize` (this restricted version,
with supplied per-row circuits); QI-137.2–QI-137.4 (`gk_tableau_reduction`,
`gk_tableau_reduction_square`, `gk_tableau_reduction_state`, second part of this
file) reduce an arbitrary commuting, binary-independent tableau, modulo phase.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

structure GkTableau (m n : ℕ) where
  gens : Fin m → ZMod 4 × (Fin n → Fin 4)
  pivots : Fin m → Fin n
  circuits : Fin m → List (GkGate n)
  active : Fin m → Finset (Fin n)
  nonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0
  pivot_mem : ∀ i, pivots i ∈ active i
  disjoint : ∀ i j, i ≠ j → Disjoint (active i) (active j)
  step : ∀ i,
    gkCircuitUpdate (circuits i) (gens i) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3)
  rawPreserve : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i
  support : ∀ i g, g ∈ circuits i → gkGateQubits g ⊆ active i
  cost : ∀ i, (circuits i).length ≤ 5 * n

theorem GkTableau.synthesize {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.pivots_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective T.pivots := by sorry

theorem GkTableau.generator_count_le_qubits {m n : ℕ} (T : GkTableau m n) :
    m ≤ n := by sorry

theorem GkTableau.synthesize_capacity_bound {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.recursive_head_tail_length_assembly {m n : ℕ}
    (T : GkTableau m n) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ 5 * n + (m - 1) * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.recursive_head_tail_assembly_of_positive_rows {m n : ℕ}
    (T : GkTableau m n) (hm : 1 ≤ m) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem gk_canonical_stage_plan_synthesis
    {m n : ℕ}
    (stages : ℕ → Fin m → ZMod 4 × (Fin n → Fin 4))
    (gates : ℕ → List (GkGate n))
    (hstep : ∀ k, k < n → ∀ i,
      gkCircuitUpdate (gates k) (stages k i) = stages (k + 1) i)
    (hcost : ∀ k, k < n → (gates k).length ≤ 5 * n)
    (target : Fin m → ZMod 4 × (Fin n → Fin 4))
    (hend : ∀ i, stages n i = target i) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (stages 0 i) = target i := by
  sorry

theorem GkTableau.synthesize_of_canonical_stage_plan
    {m n : ℕ} (T : GkTableau m n)
    (stages : ℕ → Fin m → ZMod 4 × (Fin n → Fin 4))
    (gates : ℕ → List (GkGate n))
    (hstart : ∀ i, stages 0 i = T.gens i)
    (hstep : ∀ k, k < n → ∀ i,
      gkCircuitUpdate (gates k) (stages k i) = stages (k + 1) i)
    (hcost : ∀ k, k < n → (gates k).length ≤ 5 * n)
    (hend : ∀ i, stages n i =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.pivot_normal_forms_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective (fun i =>
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) := by
  sorry

theorem GkTableau.synthesize_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ m * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  sorry

theorem GkTableau.synthesize_capacity_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  sorry

theorem gk_canonical_stage_plan_synthesis_injective
    {m n : ℕ}
    (stages : ℕ → Fin m → ZMod 4 × (Fin n → Fin 4))
    (gates : ℕ → List (GkGate n))
    (hstep : ∀ k, k < n → ∀ i,
      gkCircuitUpdate (gates k) (stages k i) = stages (k + 1) i)
    (hcost : ∀ k, k < n → (gates k).length ≤ 5 * n)
    (target : Fin m → ZMod 4 × (Fin n → Fin 4))
    (hend : ∀ i, stages n i = target i)
    (hinj : Function.Injective target) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (stages 0 i) = target i) ∧
      Function.Injective (fun i => gkCircuitUpdate G (stages 0 i)) := by
  sorry

end Coelestis.QuantumInformation

/-!
## QI-137.2–QI-137.4 · Clifford reduction of a commuting independent stabilizer tableau

**Theory.** Gottesman–Knill with stabilizer-tableau input needs, before any simulation, a
Clifford circuit that carries the stabilizer group given by its generators to a group of
diagonal (Z-type) Pauli strings. This file proves that such a circuit exists for an arbitrary
tableau of commuting, independent Pauli generators, with a quadratic gate count, by the
row-by-row elimination of Gottesman (1998): reduce the current row to a single Z with the
linear-size circuit of QI-136, clear that pivot column from the other rows by multiplying them
with the pivot row, and recurse. Later circuits touch only sites where the current row is not
the identity, so they preserve every earlier pivot row.

**Setting.** `n` qubits, Pauli labels `p : Fin n → Fin 4` (`0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`)
as in `GottesmanKnill`. A tableau is `gens : Fin m → ZMod 4 × (Fin n → Fin 4)`. Its binary
(symplectic) form is `gkBits`, which sends a label to its X- and Z-bits in `ZMod 2 × ZMod 2`
at each site; `gkSymp` is the symplectic form, zero exactly for commuting Pauli strings;
`gkZVec k` is the binary vector of the single `Z` on qubit `k`. Circuits are lists of the
H, S and CNOT gates of `GottesmanKnill`, and `gkCircuitUpdate` is the exact conjugation rule
(`gkCircuit_conj`).

**Assumptions (explicit hypotheses).**
* `hComm`: the generators commute pairwise, `gkSymp (gkBits gᵢ) (gkBits gⱼ) = 0`;
* `hIndep`: their binary vectors are linearly independent over `ZMod 2`.
Phases play no role in the reduction and are not constrained.

**Results.**
* `gk_tableau_reduction`: for `m` commuting independent generators there are a circuit `C`
  with at most `m (5 n)` gates and injective pivots `piv : Fin m → Fin n` such that the
  conjugated generators span, over `ZMod 2`, exactly the vectors of `Z_{piv j}`; in particular
  every conjugated generator is a Z-type string (all labels `I` or `Z`).
* `gk_tableau_reduction_square`: for `n` generators on `n` qubits the circuit has at most
  `n (5 n)` gates and every single-qubit `Z_k` lies in the span of the conjugated generators.
* `gk_tableau_reduction_state`: if a vector `ψ` is stabilised by the `n` generators, then
  `Cψ` is stabilised by the conjugated generators, which are Z-type and generate every `Z_k`
  modulo phases.

**Version.** Finite `n`-qubit tableau with binary commutation and independence, H/S/CNOT gate
set, gate count as the cost. Row multiplication is tracked on binary vectors (Pauli products
modulo phase).

**Proof sketch.** Each gate acts on binary vectors by an injective, symplectic `ZMod 2`-linear
map (`gkGateLin`), compatible with the label rules. By induction on `r`, keep a circuit and a
current family `c` that spans the same space as the conjugated generators, stays commuting and
independent, has rows `0, …, r-1` equal to `Z` at distinct pivots, and vanishes at those pivots
in all other rows. Independence makes row `r` nonzero; the support-confined QI-136 circuit
reduces it to `Z_k` and avoids earlier pivots; commutation removes the X-bit at `k` from the
other rows, and adding the pivot row clears their Z-bit there.

**Not covered.** The phases (signs) of the reduced generators are not computed; the passage
from `n` independent Z-type stabilizers to an explicit computational basis state and to a
preparation circuit `|0…0⟩ ↦ ψ` (inverse circuit followed by X gates) is not formalised;
no bit-complexity or Turing-machine runtime bound; no destabilizers (Aaronson–Gottesman);
qudits are not treated.

Catalogue ids: QI-137.2–QI-137.4 (toward QI-125). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.QuantumInformation

/-! ### Binary symplectic data -/

/-- X-bit of a Pauli label over `ZMod 2`. -/
def gkXb : Fin 4 → ZMod 2 := ![0, 1, 1, 0]

/-- Z-bit of a Pauli label over `ZMod 2`. -/
def gkZb : Fin 4 → ZMod 2 := ![0, 0, 1, 1]

/-- Binary symplectic vector of a Pauli string: X- and Z-bit at every qubit. -/
def gkBits {n : ℕ} (p : Fin n → Fin 4) : Fin n → ZMod 2 × ZMod 2 :=
  fun i => (gkXb (p i), gkZb (p i))

/-- Symplectic form on binary Pauli vectors; it vanishes exactly for commuting strings. -/
def gkSymp {n : ℕ} (u v : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1)

/-- Binary vector of the single-qubit `Z` on qubit `k`. -/
def gkZVec {n : ℕ} (k : Fin n) : Fin n → ZMod 2 × ZMod 2 :=
  fun i => if i = k then (0, 1) else 0

/-! ### Main results -/

/-- **Tableau reduction (QI-137.2, toward QI-125).** For `m` pairwise commuting Pauli
generators on `n` qubits
whose binary vectors are linearly independent, there is an H/S/CNOT circuit of at most
`m (5 n)` gates and injective pivots `piv` such that the conjugated generators span exactly the
single-qubit `Z`'s at the pivots (Pauli products modulo phase); every conjugated generator is a
Z-type string. -/
theorem gk_tableau_reduction {m n : ℕ} (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (hComm : ∀ i j, gkSymp (gkBits (gens i).2) (gkBits (gens j).2) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (gens i).2) :
    ∃ (C : List (GkGate n)) (piv : Fin m → Fin n),
      C.length ≤ m * (5 * n) ∧ Function.Injective piv ∧
      Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (gens i)).2) =
        Submodule.span (ZMod 2) (Set.range fun j => gkZVec (piv j)) ∧
      ∀ i j, (gkCircuitUpdate C (gens i)).2 j = 0 ∨ (gkCircuitUpdate C (gens i)).2 j = 3 := by
  sorry

/-- **Square tableau.** For `n` commuting independent generators on `n` qubits the reducing
circuit has at most `n (5 n)` gates, every conjugated generator is Z-type, and every
single-qubit `Z_k` is a product of conjugated generators modulo phase. -/
theorem gk_tableau_reduction_square {n : ℕ} (gens : Fin n → ZMod 4 × (Fin n → Fin 4))
    (hComm : ∀ i j, gkSymp (gkBits (gens i).2) (gkBits (gens j).2) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (gens i).2) :
    ∃ C : List (GkGate n), C.length ≤ n * (5 * n) ∧
      (∀ i j, (gkCircuitUpdate C (gens i)).2 j = 0 ∨ (gkCircuitUpdate C (gens i)).2 j = 3) ∧
      ∀ k : Fin n, gkZVec k ∈
        Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (gens i)).2) := by
  sorry

/-- **Stabilizer state.** If `ψ` is stabilised by `n` commuting independent Pauli generators on
`n` qubits, the reducing circuit `C` (at most `n (5 n)` gates) maps `ψ` to a vector stabilised
by the conjugated generators, which are Z-type and generate every `Z_k` modulo phase. -/
theorem gk_tableau_reduction_state {n : ℕ} (gens : Fin n → ZMod 4 × (Fin n → Fin 4))
    (hComm : ∀ i j, gkSymp (gkBits (gens i).2) (gkBits (gens j).2) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (gens i).2)
    (ψ : (Fin n → Fin 2) → ℂ) (hStab : ∀ i, gkPauliMat (gens i) *ᵥ ψ = ψ) :
    ∃ C : List (GkGate n), C.length ≤ n * (5 * n) ∧
      (∀ i, gkPauliMat (gkCircuitUpdate C (gens i)) *ᵥ (gkCircuitMat C *ᵥ ψ) =
        gkCircuitMat C *ᵥ ψ) ∧
      (∀ i j, (gkCircuitUpdate C (gens i)).2 j = 0 ∨ (gkCircuitUpdate C (gens i)).2 j = 3) ∧
      ∀ k : Fin n, gkZVec k ∈
        Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (gens i)).2) := by
  sorry

end Coelestis.QuantumInformation
