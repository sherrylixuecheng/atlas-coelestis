import Coelestis.QuantumInformation.StabilizerRowEchelonSynthesis
import Coelestis.QuantumInformation.StabilizerSinglePauliReduction

/-!
# QI-137 · Finite stabilizer tableau synthesis and reduction (toward QI-125)

A finite tableau packages the row-level invariants needed by the synthesis
argument.  The rows are nonzero, each row has a selected
pivot inside an active support, and the active supports are disjoint.  Circuits
are confined to their own support, so preservation of earlier pivots is derived
rather than supplied as a black-box hypothesis.
Human route: Gottesman--Knill tableau reduction, Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.

Catalogue id: QI-137. QI-137.1 is `GkTableau.synthesize` (this restricted version,
with supplied per-row circuits); QI-137.2–QI-137.4 (`gk_tableau_reduction`,
`gk_tableau_reduction_square`, `gk_tableau_reduction_state`, second part of this
file) reduce an arbitrary commuting, binary-independent tableau, modulo phase.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

private theorem gk_gate_update_of_zero_support {n : ℕ} (g : GkGate n)
    (z : ZMod 4) (p : Fin n → Fin 4)
    (hz : ∀ i ∈ gkGateQubits g, p i = 0) :
    gkGateUpdate g (z, p) = (z, p) := by
  cases g with
  | h j =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      simp [gkGateUpdate, gkHRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj]
  | s j =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      simp [gkGateUpdate, gkSRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj]
  | cnot j t hjt =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      have ht : p t = 0 := hz t (by simp [gkGateQubits])
      have hUpd : Function.update (Function.update p j 0) t 0 = p := by
        funext i
        by_cases hit : i = t
        · subst i
          simp [Function.update_of_ne hjt.symm, ht]
        · by_cases hij' : i = j
          · subst i
            simp [Function.update_of_ne hjt, hj]
          · simp [Function.update_of_ne hit, Function.update_of_ne hij']
      simp [gkGateUpdate, gkCnotRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj, ht, hUpd]

private theorem gk_circuit_update_of_zero_support {n : ℕ} (C : List (GkGate n))
    (z : ZMod 4) (p : Fin n → Fin 4)
    (hz : ∀ g ∈ C, ∀ i ∈ gkGateQubits g, p i = 0) :
    gkCircuitUpdate C (z, p) = (z, p) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
      rw [gkCircuitUpdate, gk_gate_update_of_zero_support g z p
        (hz g (List.mem_cons_self))]
      apply ih
      intro h hh i hi
      exact hz h (List.mem_cons_of_mem g hh) i hi

private theorem gk_stage_append_update {n : ℕ} (A B : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitUpdate (A ++ B) x = gkCircuitUpdate B (gkCircuitUpdate A x) := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => exact ih (gkGateUpdate a x)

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

/-- A row-echelon finite tableau admits simultaneous pivot synthesis.

The commutation field is retained as part of the tableau contract.  The actual
finite synthesis uses the support separation to derive preservation of every
already reduced row, then applies the row-echelon theorem.
-/
theorem GkTableau.synthesize {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  exact gk_multi_pauli_pivot_exists_of_row_echelon_support
    T.gens T.pivots T.circuits T.active T.nonzero T.pivot_mem T.disjoint
    T.step T.support T.cost

/-! Disjoint active supports force distinct pivot sites.  This finite capacity
invariant is needed before a full tableau-to-circuit construction. -/
theorem GkTableau.pivots_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective T.pivots := by
  intro i j hij
  by_contra hne
  have hdisj := T.disjoint i j hne
  have hnot : T.pivots i ∉ T.active j :=
    Finset.disjoint_left.mp hdisj (T.pivot_mem i)
  exact hnot (hij ▸ T.pivot_mem j)

theorem GkTableau.pivot_normal_forms_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective (fun i =>
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) := by
  intro i j hEq
  by_contra hne
  have hp : T.pivots i ≠ T.pivots j := T.pivots_injective.ne hne
  have hVec := congrArg Prod.snd hEq
  have hAt := congrFun hVec (T.pivots i)
  have hbad : (3 : Fin 4) = 0 := by
    simpa [Function.update, hp] using hAt
  exact by norm_num at hbad

theorem GkTableau.synthesize_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ m * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  obtain ⟨G, hG, hRows⟩ := T.synthesize
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply T.pivot_normal_forms_injective
  calc
    ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) =
        gkCircuitUpdate G (T.gens i) := (hRows i).symm
    _ = gkCircuitUpdate G (T.gens j) := hEq
    _ = ((T.gens j).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots j) 3) := hRows j

theorem GkTableau.generator_count_le_qubits {m n : ℕ} (T : GkTableau m n) :
    m ≤ n := by
  simpa using Fintype.card_le_of_injective T.pivots T.pivots_injective

/-- A tableau with disjoint active supports has a simultaneous synthesis whose
gate count is bounded using the physical number of qubits alone.

The row-wise bound is first assembled into `m * (5*n)` gates. Injective
pivots then give `m ≤ n`, so the same circuit has the parent-level bound
`n * (5*n)` without an additional assumption on the number of generators.
-/
theorem GkTableau.synthesize_capacity_bound {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  obtain ⟨G, hG, hrows⟩ := T.synthesize
  have hmn : m ≤ n := T.generator_count_le_qubits
  have hbound : m * (5 * n) ≤ n * (5 * n) :=
    Nat.mul_le_mul_right (5 * n) hmn
  exact ⟨G, hG.trans hbound, hrows⟩

theorem GkTableau.synthesize_capacity_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  obtain ⟨G, hG, hRows⟩ := T.synthesize_capacity_bound
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply T.pivot_normal_forms_injective
  calc
    ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) =
        gkCircuitUpdate G (T.gens i) := (hRows i).symm
    _ = gkCircuitUpdate G (T.gens j) := hEq
    _ = ((T.gens j).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots j) 3) := hRows j

theorem GkTableau.recursive_head_tail_length_assembly {m n : ℕ}
    (T : GkTableau m n) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ 5 * n + (m - 1) * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  constructor
  · rw [List.length_append]
    exact Nat.add_le_add hHeadCost hTailCost
  · exact hCombined

theorem GkTableau.recursive_head_tail_assembly_of_positive_rows {m n : ℕ}
    (T : GkTableau m n) (hm : 1 ≤ m) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  constructor
  · rw [List.length_append]
    have hsum := Nat.add_le_add hHeadCost hTailCost
    have hle : 5 * n ≤ m * (5 * n) := by
      simpa using (Nat.mul_le_mul_right (5 * n) hm)
    have hEq : 5 * n + (m - 1) * (5 * n) = m * (5 * n) := by
      rw [Nat.mul_sub_right_distrib]
      simp only [one_mul]
      exact Nat.add_sub_of_le hle
    exact hsum.trans_eq hEq
  · exact hCombined

/-! A canonical finite stage plan is enough to assemble an arbitrary tableau
action. The missing algorithmic work is isolated in the explicit `hstep`
witnesses; once supplied, the stage circuits concatenate with the quadratic
gate bound. -/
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
  let G := (List.range n).flatMap gates
  have hprefix : ∀ k ≤ n, ∀ i,
      gkCircuitUpdate ((List.range k).flatMap gates) (stages 0 i) = stages k i := by
    intro k hk
    induction k with
    | zero =>
        intro i
        simp [gkCircuitUpdate]
    | succ k ih =>
        intro i
        have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          gk_stage_append_update, ih (Nat.le_of_lt hkn)]
        exact hstep k hkn i
  have hlist : ∀ l : List ℕ, (∀ k ∈ l, (gates k).length ≤ 5 * n) →
      (l.flatMap gates).length ≤ l.length * (5 * n) := by
    intro l hl
    induction l with
    | nil => simp
    | cons k l ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hk := hl k (by simp)
        have hl' : ∀ j ∈ l, (gates j).length ≤ 5 * n := by
          intro j hj
          exact hl j (by simp [hj])
        have hi := ih hl'
        calc
          (gates k).length + (List.flatMap gates l).length ≤
              5 * n + l.length * (5 * n) := Nat.add_le_add hk hi
          _ = (l.length + 1) * (5 * n) := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_comm _ _
  have hlen : G.length ≤ n * (5 * n) := by
    dsimp [G]
    apply (hlist (List.range n) ?_).trans_eq
    simp
    intro k hk
    exact hcost k (List.mem_range.mp hk)
  refine ⟨G, hlen, ?_⟩
  intro i
  simpa [G] using (hprefix n le_rfl i).trans (hend i)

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
  obtain ⟨G, hG, hRows⟩ := gk_canonical_stage_plan_synthesis
    stages gates hstep hcost target hend
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply hinj
  calc
    target i = gkCircuitUpdate G (stages 0 i) := (hRows i).symm
    _ = gkCircuitUpdate G (stages 0 j) := hEq
    _ = target j := hRows j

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
  obtain ⟨G, hG, hrows⟩ := gk_canonical_stage_plan_synthesis
    stages gates hstep hcost (fun i =>
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) hend
  refine ⟨G, hG, ?_⟩
  intro i
  calc
    gkCircuitUpdate G (T.gens i) = gkCircuitUpdate G (stages 0 i) := by
      rw [hstart i]
    _ = ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := hrows i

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

/-! ### Finite label tables -/

private theorem gkr_H_xb (a : Fin 4) : gkXb (gkHRule a).2 = gkZb a := by
  revert a; decide

private theorem gkr_H_zb (a : Fin 4) : gkZb (gkHRule a).2 = gkXb a := by
  revert a; decide

private theorem gkr_S_xb (a : Fin 4) : gkXb (gkSRule a).2 = gkXb a := by
  revert a; decide

private theorem gkr_S_zb (a : Fin 4) : gkZb (gkSRule a).2 = gkZb a + gkXb a := by
  revert a; decide

private theorem gkr_C_ctrl_xb (a b : Fin 4) : gkXb (gkCnotRule a b).2.1 = gkXb a := by
  revert a b; decide

private theorem gkr_C_ctrl_zb (a b : Fin 4) :
    gkZb (gkCnotRule a b).2.1 = gkZb a + gkZb b := by
  revert a b; decide

private theorem gkr_C_targ_xb (a b : Fin 4) :
    gkXb (gkCnotRule a b).2.2 = gkXb b + gkXb a := by
  revert a b; decide

private theorem gkr_C_targ_zb (a b : Fin 4) : gkZb (gkCnotRule a b).2.2 = gkZb b := by
  revert a b; decide

private theorem gkr_xb_eq_zero_iff (a : Fin 4) : gkXb a = 0 ↔ a = 0 ∨ a = 3 := by
  revert a; decide

/-- The label with prescribed X- and Z-bits. -/
private def gkLabel (w : ZMod 2 × ZMod 2) : Fin 4 :=
  if w.1 = 0 then (if w.2 = 0 then 0 else 3) else (if w.2 = 0 then 1 else 2)

private theorem gkr_label_bits (w : ZMod 2 × ZMod 2) :
    (gkXb (gkLabel w), gkZb (gkLabel w)) = w := by
  obtain ⟨x, z⟩ := w
  revert x z; decide

private theorem gkr_label_eq_zero_iff (w : ZMod 2 × ZMod 2) : gkLabel w = 0 ↔ w = 0 := by
  obtain ⟨x, z⟩ := w
  revert x z; decide

/-- The Pauli string with a prescribed binary vector. -/
private def gkLabels {n : ℕ} (v : Fin n → ZMod 2 × ZMod 2) : Fin n → Fin 4 :=
  fun i => gkLabel (v i)

private theorem gkr_bits_labels {n : ℕ} (v : Fin n → ZMod 2 × ZMod 2) :
    gkBits (gkLabels v) = v := by
  funext i
  exact gkr_label_bits (v i)

private theorem gkr_zvec_self {n : ℕ} (k : Fin n) : gkZVec k k = (0, 1) := by
  simp [gkZVec]

private theorem gkr_zvec_ne {n : ℕ} (k i : Fin n) (h : i ≠ k) : gkZVec k i = 0 := by
  simp [gkZVec, h]

private theorem gkr_bits_zlabel {n : ℕ} (k : Fin n) :
    gkBits (fun j => if j = k then (3 : Fin 4) else 0) = gkZVec k := by
  funext i
  by_cases hik : i = k
  · simp only [gkBits, gkZVec, if_pos hik]
    decide
  · simp only [gkBits, gkZVec, if_neg hik]
    decide

/-- Clearing a commuting row at a `Z` pivot: when the X-bit vanishes, adding the pivot
`Z` as often as the Z-bit says leaves the identity. -/
private theorem gkr_clear_pivot (w : ZMod 2 × ZMod 2) (hw : w.1 = 0) :
    w + w.2 • ((0, 1) : ZMod 2 × ZMod 2) = 0 := by
  obtain ⟨x, z⟩ := w
  simp only at hw
  subst hw
  revert z; decide

/-! ### Gates as linear maps on binary vectors -/

private def gkHLin {n : ℕ} (j : Fin n) :
    (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) where
  toFun := fun v i =>
    (if i = j then (v i).2 else (v i).1, if i = j then (v i).1 else (v i).2)
  map_add' := by
    intro u v
    funext i
    refine Prod.ext ?_ ?_ <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      (try split_ifs) <;> ring
  map_smul' := by
    intro a v
    funext i
    refine Prod.ext ?_ ?_ <;>
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      (try split_ifs) <;> ring

private def gkSLin {n : ℕ} (j : Fin n) :
    (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) where
  toFun := fun v i => ((v i).1, if i = j then (v i).2 + (v i).1 else (v i).2)
  map_add' := by
    intro u v
    funext i
    refine Prod.ext ?_ ?_ <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      (try split_ifs) <;> ring
  map_smul' := by
    intro a v
    funext i
    refine Prod.ext ?_ ?_ <;>
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      (try split_ifs) <;> ring

private def gkCnotLin {n : ℕ} (j t : Fin n) :
    (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) where
  toFun := fun v i =>
    (if i = t then (v t).1 + (v j).1 else (v i).1, if i = j then (v j).2 + (v t).2 else (v i).2)
  map_add' := by
    intro u v
    funext i
    refine Prod.ext ?_ ?_ <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      (try split_ifs) <;> ring
  map_smul' := by
    intro a v
    funext i
    refine Prod.ext ?_ ?_ <;>
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      (try split_ifs) <;> ring

private theorem gkHLin_apply {n : ℕ} (j : Fin n) (v : Fin n → ZMod 2 × ZMod 2) (i : Fin n) :
    gkHLin j v i =
      (if i = j then (v i).2 else (v i).1, if i = j then (v i).1 else (v i).2) := rfl

private theorem gkSLin_apply {n : ℕ} (j : Fin n) (v : Fin n → ZMod 2 × ZMod 2) (i : Fin n) :
    gkSLin j v i = ((v i).1, if i = j then (v i).2 + (v i).1 else (v i).2) := rfl

private theorem gkCnotLin_apply {n : ℕ} (j t : Fin n) (v : Fin n → ZMod 2 × ZMod 2)
    (i : Fin n) :
    gkCnotLin j t v i =
      (if i = t then (v t).1 + (v j).1 else (v i).1,
        if i = j then (v j).2 + (v t).2 else (v i).2) := rfl

/-- Binary action of one gate. -/
private def gkGateLin {n : ℕ} :
    GkGate n → (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2)
  | .h j => gkHLin j
  | .s j => gkSLin j
  | .cnot j t _ => gkCnotLin j t

/-- Binary action of a circuit, head gate first. -/
private def gkCircLin {n : ℕ} :
    List (GkGate n) → (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2)
  | [] => LinearMap.id
  | g :: gs => (gkCircLin gs).comp (gkGateLin g)

private theorem gkCircLin_nil {n : ℕ} (v : Fin n → ZMod 2 × ZMod 2) :
    gkCircLin ([] : List (GkGate n)) v = v := rfl

private theorem gkCircLin_append {n : ℕ} (A B : List (GkGate n))
    (v : Fin n → ZMod 2 × ZMod 2) :
    gkCircLin (A ++ B) v = gkCircLin B (gkCircLin A v) := by
  induction A generalizing v with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append, gkCircLin, LinearMap.comp_apply]
    exact ih _

/-- The binary action agrees with the classical label update of `GottesmanKnill`. -/
private theorem gkGateLin_bits {n : ℕ} (g : GkGate n) (x : ZMod 4 × (Fin n → Fin 4)) :
    gkGateLin g (gkBits x.2) = gkBits (gkGateUpdate g x).2 := by
  cases g with
  | h j =>
    funext i
    by_cases hij : i = j
    · subst hij
      simp [gkGateLin, gkHLin_apply, gkGateUpdate, gkBits, gkr_H_xb, gkr_H_zb]
    · simp [gkGateLin, gkHLin_apply, gkGateUpdate, gkBits, hij, Function.update_of_ne hij]
  | s j =>
    funext i
    by_cases hij : i = j
    · subst hij
      simp [gkGateLin, gkSLin_apply, gkGateUpdate, gkBits, gkr_S_xb, gkr_S_zb]
    · simp [gkGateLin, gkSLin_apply, gkGateUpdate, gkBits, hij, Function.update_of_ne hij]
  | cnot j t hjt =>
    funext i
    by_cases hij : i = j
    · subst hij
      simp [gkGateLin, gkCnotLin_apply, gkGateUpdate, gkBits, hjt, hjt.symm,
        Function.update_of_ne hjt, gkr_C_ctrl_xb, gkr_C_ctrl_zb]
    · by_cases hit : i = t
      · subst hit
        simp [gkGateLin, gkCnotLin_apply, gkGateUpdate, gkBits, hij, hjt, hjt.symm,
          gkr_C_targ_xb, gkr_C_targ_zb]
      · simp [gkGateLin, gkCnotLin_apply, gkGateUpdate, gkBits, hij, hit,
          Function.update_of_ne hij, Function.update_of_ne hit]

private theorem gkCircLin_bits {n : ℕ} (C : List (GkGate n)) (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircLin C (gkBits x.2) = gkBits (gkCircuitUpdate C x).2 := by
  induction C generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [gkCircLin, gkCircuitUpdate, LinearMap.comp_apply]
    rw [gkGateLin_bits, ih]

private theorem gkCircLin_bits' {n : ℕ} (C : List (GkGate n)) (z : ZMod 4)
    (p : Fin n → Fin 4) :
    gkCircLin C (gkBits p) = gkBits (gkCircuitUpdate C (z, p)).2 :=
  gkCircLin_bits C (z, p)

private theorem gkGateLin_invol {n : ℕ} (g : GkGate n) (v : Fin n → ZMod 2 × ZMod 2) :
    gkGateLin g (gkGateLin g v) = v := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  cases g with
  | h j =>
    funext i
    by_cases hij : i = j
    · subst hij
      simp [gkGateLin, gkHLin_apply]
    · simp [gkGateLin, gkHLin_apply, hij]
  | s j =>
    funext i
    by_cases hij : i = j
    · subst hij
      refine Prod.ext ?_ ?_
      · simp [gkGateLin, gkSLin_apply]
      · simp [gkGateLin, gkSLin_apply, add_assoc, h2]
    · simp [gkGateLin, gkSLin_apply, hij]
  | cnot j t hjt =>
    funext i
    by_cases hij : i = j
    · subst hij
      refine Prod.ext ?_ ?_
      · simp [gkGateLin, gkCnotLin_apply, hjt]
      · simp [gkGateLin, gkCnotLin_apply, hjt, hjt.symm, add_assoc, h2]
    · by_cases hit : i = t
      · subst hit
        refine Prod.ext ?_ ?_
        · simp [gkGateLin, gkCnotLin_apply, hij, Ne.symm hij, hjt, hjt.symm, add_assoc, h2]
        · simp [gkGateLin, gkCnotLin_apply, hij, Ne.symm hij, hjt, hjt.symm]
      · simp [gkGateLin, gkCnotLin_apply, hij, hit]

private theorem gkGateLin_injective {n : ℕ} (g : GkGate n) :
    Function.Injective (gkGateLin g) := by
  intro u v huv
  have h := congrArg (gkGateLin g) huv
  rwa [gkGateLin_invol, gkGateLin_invol] at h

private theorem gkCircLin_injective {n : ℕ} (C : List (GkGate n)) :
    Function.Injective (gkCircLin C) := by
  induction C with
  | nil =>
    intro u v huv
    simpa [gkCircLin_nil] using huv
  | cons g gs ih =>
    intro u v huv
    simp only [gkCircLin, LinearMap.comp_apply] at huv
    exact gkGateLin_injective g (ih huv)

/-! ### The symplectic form -/

private theorem gkSymp_add_left {n : ℕ} (u w v : Fin n → ZMod 2 × ZMod 2) :
    gkSymp (u + w) v = gkSymp u v + gkSymp w v := by
  unfold gkSymp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

private theorem gkSymp_add_right {n : ℕ} (u v w : Fin n → ZMod 2 × ZMod 2) :
    gkSymp u (v + w) = gkSymp u v + gkSymp u w := by
  unfold gkSymp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

private theorem gkSymp_smul_left {n : ℕ} (a : ZMod 2) (u v : Fin n → ZMod 2 × ZMod 2) :
    gkSymp (a • u) v = a * gkSymp u v := by
  unfold gkSymp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem gkSymp_smul_right {n : ℕ} (a : ZMod 2) (u v : Fin n → ZMod 2 × ZMod 2) :
    gkSymp u (a • v) = a * gkSymp u v := by
  unfold gkSymp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Commuting with a single `Z` on qubit `k` reads off the X-bit at `k`. -/
private theorem gkSymp_zvec_left {n : ℕ} (k : Fin n) (v : Fin n → ZMod 2 × ZMod 2) :
    gkSymp (gkZVec k) v = (v k).1 := by
  unfold gkSymp
  rw [Fintype.sum_eq_single k]
  · simp [gkr_zvec_self]
  · intro i hik
    simp [gkr_zvec_ne k i hik]

/-- Clifford gates preserve the symplectic form. -/
private theorem gkSymp_gateLin {n : ℕ} (g : GkGate n) (u v : Fin n → ZMod 2 × ZMod 2) :
    gkSymp (gkGateLin g u) (gkGateLin g v) = gkSymp u v := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  cases g with
  | h j =>
    unfold gkSymp
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gkGateLin, gkHLin_apply]
    split_ifs <;> ring
  | s j =>
    unfold gkSymp
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gkGateLin, gkSLin_apply]
    split_ifs
    · linear_combination ((u i).1 * (v i).1) * h2
    · ring
  | cnot j t hjt =>
    have hjx : ∀ w : Fin n → ZMod 2 × ZMod 2, (gkCnotLin j t w j).1 = (w j).1 := fun w => by
      simp [gkCnotLin_apply, hjt]
    have hjz : ∀ w : Fin n → ZMod 2 × ZMod 2,
        (gkCnotLin j t w j).2 = (w j).2 + (w t).2 := fun w => by
      simp [gkCnotLin_apply]
    have htx : ∀ w : Fin n → ZMod 2 × ZMod 2,
        (gkCnotLin j t w t).1 = (w t).1 + (w j).1 := fun w => by
      simp [gkCnotLin_apply]
    have htz : ∀ w : Fin n → ZMod 2 × ZMod 2, (gkCnotLin j t w t).2 = (w t).2 := fun w => by
      simp [gkCnotLin_apply, hjt.symm]
    have hoff : ∀ (w : Fin n → ZMod 2 × ZMod 2) (x : Fin n), x ≠ j → x ≠ t →
        gkCnotLin j t w x = w x := fun w x hxj hxt => by
      simp [gkCnotLin_apply, hxj, hxt]
    unfold gkSymp
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Fintype.sum_eq_add j t hjt]
    · simp only [gkGateLin, hjx, hjz, htx, htz]
      linear_combination ((u j).1 * (v t).2 + (u t).2 * (v j).1) * h2
    · intro x hx
      simp only [gkGateLin, hoff u x hx.1 hx.2, hoff v x hx.1 hx.2, sub_self]

private theorem gkSymp_circLin {n : ℕ} (C : List (GkGate n)) (u v : Fin n → ZMod 2 × ZMod 2) :
    gkSymp (gkCircLin C u) (gkCircLin C v) = gkSymp u v := by
  induction C generalizing u v with
  | nil => rfl
  | cons g gs ih =>
    simp only [gkCircLin, LinearMap.comp_apply]
    rw [ih, gkSymp_gateLin]

/-! ### Locality of the binary action -/

private theorem gkGateLin_apply_of_not_mem {n : ℕ} (g : GkGate n)
    (v : Fin n → ZMod 2 × ZMod 2) (i : Fin n) (hi : i ∉ gkGateQubits g) :
    gkGateLin g v i = v i := by
  cases g with
  | h j =>
    simp only [gkGateQubits, Finset.mem_singleton] at hi
    simp [gkGateLin, gkHLin_apply, hi]
  | s j =>
    simp only [gkGateQubits, Finset.mem_singleton] at hi
    simp [gkGateLin, gkSLin_apply, hi]
  | cnot j t hjt =>
    simp only [gkGateQubits, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [gkGateLin, gkCnotLin_apply, hi.1, hi.2]

private theorem gkCircLin_apply_of_avoid {n : ℕ} (C : List (GkGate n))
    (v : Fin n → ZMod 2 × ZMod 2) (i : Fin n) (hC : ∀ g ∈ C, i ∉ gkGateQubits g) :
    gkCircLin C v i = v i := by
  induction C generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [gkCircLin, LinearMap.comp_apply]
    rw [ih _ (fun g' hg' => hC g' (List.mem_cons_of_mem g hg')),
      gkGateLin_apply_of_not_mem g v i (hC g List.mem_cons_self)]

private theorem gkr_gate_update_of_zero_support {n : ℕ} (g : GkGate n)
    (z : ZMod 4) (p : Fin n → Fin 4)
    (hz : ∀ i ∈ gkGateQubits g, p i = 0) :
    gkGateUpdate g (z, p) = (z, p) := by
  cases g with
  | h j =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      simp [gkGateUpdate, gkHRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj]
  | s j =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      simp [gkGateUpdate, gkSRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj]
  | cnot j t hjt =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      have ht : p t = 0 := hz t (by simp [gkGateQubits])
      have hUpd : Function.update (Function.update p j 0) t 0 = p := by
        funext i
        by_cases hit : i = t
        · subst i
          simp [Function.update_of_ne hjt.symm, ht]
        · by_cases hij' : i = j
          · subst i
            simp [Function.update_of_ne hjt, hj]
          · simp [Function.update_of_ne hit, Function.update_of_ne hij']
      simp [gkGateUpdate, gkCnotRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj, ht, hUpd]

private theorem gkr_circuit_update_of_zero_support {n : ℕ} (C : List (GkGate n))
    (z : ZMod 4) (p : Fin n → Fin 4)
    (hz : ∀ g ∈ C, ∀ i ∈ gkGateQubits g, p i = 0) :
    gkCircuitUpdate C (z, p) = (z, p) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
      rw [gkCircuitUpdate, gkr_gate_update_of_zero_support g z p
        (hz g (List.mem_cons_self))]
      apply ih
      intro h hh i hi
      exact hz h (List.mem_cons_of_mem g hh) i hi

/-- A circuit avoiding qubit `k` fixes the binary vector of `Z_k`. -/
private theorem gkCircLin_zvec_of_avoid {n : ℕ} (C : List (GkGate n)) (k : Fin n)
    (hC : ∀ g ∈ C, k ∉ gkGateQubits g) : gkCircLin C (gkZVec k) = gkZVec k := by
  have hzero : ∀ g ∈ C, ∀ i ∈ gkGateQubits g,
      (fun j => if j = k then (3 : Fin 4) else 0) i = 0 := by
    intro g hg i hi
    have hik : i ≠ k := fun h => hC g hg (by rw [← h]; exact hi)
    exact if_neg hik
  have h := gkr_circuit_update_of_zero_support C 0 _ hzero
  calc gkCircLin C (gkZVec k)
      = gkCircLin C (gkBits fun j => if j = k then (3 : Fin 4) else 0) := by
        rw [gkr_bits_zlabel]
    _ = gkBits (gkCircuitUpdate C ((0 : ZMod 4), fun j => if j = k then (3 : Fin 4) else 0)).2 :=
        gkCircLin_bits' C 0 _
    _ = gkZVec k := by
        rw [h]
        exact gkr_bits_zlabel k

/-! ### Single-row reduction confined to the row support

This repeats the QI-136 construction (`gk_single_pauli_pivot`) and records, in addition, that
every gate acts only on qubits where the row is not the identity. -/

private theorem gkr_row_append {n : ℕ} (A B : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitUpdate (A ++ B) x = gkCircuitUpdate B (gkCircuitUpdate A x) := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => exact ih (gkGateUpdate a x)

private theorem gkr_clear_row_from {n : ℕ} (sites : List (Fin n)) (hNodup : sites.Nodup)
    (k : Fin n) (p : Fin n → Fin 4) (z : ZMod 4) (hk : p k = 3)
    (hSites : ∀ j ∈ sites, j ≠ k ∧ p j = 3) :
    gkCircuitUpdate (sites.flatMap (gkPivotGate k)) (z, p) =
      (z, fun i => if i ∈ sites then 0 else p i) := by
  induction sites generalizing p with
  | nil => simp [gkCircuitUpdate]
  | cons j sites ih =>
    have hN := List.nodup_cons.mp hNodup
    have hj := hSites j (List.mem_cons_self)
    have hp : Function.update p j 0 k = 3 := by
      rw [Function.update_of_ne hj.1.symm, hk]
    have hTail (i : Fin n) (hi : i ∈ sites) :
        i ≠ k ∧ Function.update p j 0 i = 3 := by
      have hi' := hSites i (List.mem_cons_of_mem _ hi)
      have hij : i ≠ j := by
        intro h
        exact hN.1 (h ▸ hi)
      exact ⟨hi'.1, by rw [Function.update_of_ne hij, hi'.2]⟩
    rw [List.flatMap_cons, gkr_row_append, gkPivotGate, dif_pos hj.1, gkCircuitUpdate,
      gkCircuitUpdate, gk_clear_Z_control j k hj.1 p z hj.2 hk,
      ih hN.2 _ hp hTail]
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp [hN.1]
    · simp [List.mem_cons, hij]

private theorem gkr_diagonal_site_qubits {n : ℕ} (j : Fin n) (a : Fin 4) :
    ∀ g ∈ gkDiagonalSite j a, gkGateQubits g = {j} ∧ a ≠ 0 := by
  intro g hg
  unfold gkDiagonalSite at hg
  split_ifs at hg with h1 h2
  · simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨rfl, by rw [h1]; decide⟩
  · have hq : gkGateQubits g = {j} := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨hq, by rw [h2]; decide⟩
  · simp at hg

private theorem gkr_pivot_gate_qubits {n : ℕ} (k j : Fin n) :
    ∀ g ∈ gkPivotGate k j, gkGateQubits g = {j, k} := by
  intro g hg
  unfold gkPivotGate at hg
  split_ifs at hg with hjk
  · simp only [List.mem_singleton] at hg
    subst hg
    rfl
  · simp at hg

private theorem gkr_single_pauli_pivot_supported {n : ℕ} (p : Fin n → Fin 4) (k : Fin n)
    (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G ((0 : ZMod 4), p) =
        ((0 : ZMod 4), fun j => if j = k then 3 else 0) ∧
      ∀ g ∈ G, ∀ i ∈ gkGateQubits g, p i ≠ 0 := by
  let q : Fin n → Fin 4 := fun j => if p j = 0 then 0 else 3
  let diagG := (List.finRange n).flatMap fun j => gkDiagonalSite j (p j)
  let sites := (List.finRange n).filter (fun j => decide (j ≠ k ∧ q j = 3))
  let clearG := sites.flatMap (gkPivotGate k)
  have hSites (j : Fin n) : j ∈ sites ↔ j ≠ k ∧ q j = 3 := by simp [sites]
  have hN : sites.Nodup := (List.nodup_finRange n).filter _
  have hq : q k = 3 := if_neg hk
  have hDiag := gk_diagonal_pauli_row p (0 : ZMod 4)
  have hClear := gkr_clear_row_from sites hN k q 0 hq (fun j hj => (hSites j).mp hj)
  have hBound (S : List (Fin n)) : (S.flatMap (gkPivotGate k)).length ≤ S.length := by
    induction S with
    | nil => rfl
    | cons j S ih =>
      have hj : (gkPivotGate k j).length ≤ 1 := by unfold gkPivotGate; split <;> simp
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have hLength : clearG.length ≤ n :=
    (hBound sites).trans (by
      simpa only [sites, List.length_finRange] using
        (List.length_filter_le (fun j => decide (j ≠ k ∧ q j = 3)) (List.finRange n)))
  refine ⟨diagG ++ clearG, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have h : diagG.length ≤ 4 * n := hDiag.2
    omega
  · rw [gkr_row_append, show gkCircuitUpdate diagG (0, p) = (0, q) from hDiag.1]
    change gkCircuitUpdate (sites.flatMap (gkPivotGate k)) (0, q) = _
    rw [hClear]
    congr 1
    funext j
    by_cases hj : j = k
    · subst j
      simp [hSites, hq]
    · by_cases hp : p j = 0 <;> simp [hSites, q, hp, hj]
  · intro g hg i hi
    rcases List.mem_append.mp hg with hgD | hgC
    · obtain ⟨j, -, hgj⟩ := List.mem_flatMap.mp hgD
      obtain ⟨hgq, hpj⟩ := gkr_diagonal_site_qubits j (p j) g hgj
      rw [hgq, Finset.mem_singleton] at hi
      rw [hi]
      exact hpj
    · obtain ⟨j, hjS, hgj⟩ := List.mem_flatMap.mp hgC
      have hpj : p j ≠ 0 := by
        intro h0
        have h3 : q j = 3 := ((hSites j).mp hjS).2
        have h0' : q j = 0 := if_pos h0
        rw [h0'] at h3
        exact absurd h3 (by decide)
      rw [gkr_pivot_gate_qubits k j g hgj, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hij | hik
      · rw [hij]; exact hpj
      · rw [hik]; exact hk

/-! ### Row operations -/

/-- Adding multiples of one row to the others (never to itself) keeps independence. -/
private theorem gkr_linearIndependent_add_smul {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (c : Fin m → V) (R : Fin m) (μ : Fin m → ZMod 2) (hμ : μ R = 0)
    (hc : LinearIndependent (ZMod 2) c) :
    LinearIndependent (ZMod 2) fun i => c i + μ i • c R := by
  rw [Fintype.linearIndependent_iff] at hc ⊢
  intro g hg
  have hexp : ∑ i, g i • (c i + μ i • c R) = ∑ i, g i • c i + (∑ j, g j * μ j) • c R := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add, smul_smul]
  have hsum : ∑ i, (g i + if i = R then ∑ j, g j * μ j else 0) • c i = 0 := by
    have h1 : ∑ i, (g i + if i = R then ∑ j, g j * μ j else 0) • c i =
        ∑ i, g i • c i + (∑ j, g j * μ j) • c R := by
      simp [add_smul, Finset.sum_add_distrib, ite_smul, Finset.sum_ite_eq']
    rw [h1, ← hexp]
    exact hg
  have hh := hc _ hsum
  have hoff : ∀ i, i ≠ R → g i = 0 := fun i hi => by simpa [hi] using hh i
  have hS0 : ∑ j, g j * μ j = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : j = R
    · rw [hj, hμ, mul_zero]
    · rw [hoff j hj, zero_mul]
  intro i
  by_cases hi : i = R
  · have hR := hh R
    rw [if_pos rfl, hS0, add_zero] at hR
    rw [hi]
    exact hR
  · exact hoff i hi

/-- Vectors whose X-bits all vanish (Z-type Pauli strings modulo phase). -/
private def gkZTypeSub (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2) where
  carrier := {v | ∀ i, (v i).1 = 0}
  add_mem' := by
    intro a b ha hb i
    have hai : (a i).1 = 0 := ha i
    have hbi : (b i).1 = 0 := hb i
    show ((a + b) i).1 = 0
    rw [Pi.add_apply, Prod.fst_add, hai, hbi, add_zero]
  zero_mem' := by
    intro i
    rfl
  smul_mem' := by
    intro c v hv i
    have hvi : (v i).1 = 0 := hv i
    show ((c • v) i).1 = 0
    rw [Pi.smul_apply, Prod.smul_fst, hvi, smul_zero]

private theorem gkZTypeSub_mem {n : ℕ} {v : Fin n → ZMod 2 × ZMod 2} :
    v ∈ gkZTypeSub n ↔ ∀ i, (v i).1 = 0 := Iff.rfl

private theorem gkr_zvec_span_le {m n : ℕ} (piv : Fin m → Fin n) :
    Submodule.span (ZMod 2) (Set.range fun j => gkZVec (piv j)) ≤ gkZTypeSub n := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, gkZTypeSub_mem]
  intro i
  show (gkZVec (piv j) i).1 = 0
  by_cases h : i = piv j
  · simp [h, gkr_zvec_self]
  · simp [gkr_zvec_ne _ _ h]

/-! ### The elimination loop -/

/-- After `r` steps: a circuit of at most `r (5 n)` gates and a current family `c` with the
same span as the conjugated input, commuting and independent, whose first `r` rows are `Z` at
distinct pivots and which vanishes at those pivots in every other row. -/
private theorem gkr_reduce_prefix {m n : ℕ} (b : Fin m → Fin n → ZMod 2 × ZMod 2)
    (hComm : ∀ i j, gkSymp (b i) (b j) = 0) (hIndep : LinearIndependent (ZMod 2) b) :
    ∀ r : ℕ, r ≤ m → ∃ (C : List (GkGate n)) (c : Fin m → Fin n → ZMod 2 × ZMod 2)
      (piv : Fin m → Fin n),
      C.length ≤ r * (5 * n) ∧
      Submodule.span (ZMod 2) (Set.range c) =
        Submodule.span (ZMod 2) (Set.range fun i => gkCircLin C (b i)) ∧
      LinearIndependent (ZMod 2) c ∧
      (∀ i j, gkSymp (c i) (c j) = 0) ∧
      (∀ j : Fin m, j.val < r → c j = gkZVec (piv j)) ∧
      (∀ i j : Fin m, j.val < r → i ≠ j → c i (piv j) = 0) := by
  intro r
  induction r with
  | zero =>
    intro _
    have hpiv : Nonempty (Fin m → Fin n) := by
      by_cases hn : 0 < n
      · exact ⟨fun _ => ⟨0, hn⟩⟩
      · refine ⟨fun j => absurd ?_ (hIndep.ne_zero j)⟩
        funext i
        exact absurd i.2 (by omega)
    obtain ⟨piv0⟩ := hpiv
    refine ⟨[], b, piv0, by simp, ?_, hIndep, hComm, ?_, ?_⟩
    · rfl
    · intro j hj
      exact absurd hj (Nat.not_lt_zero _)
    · intro i j hj
      exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    intro hr
    obtain ⟨C, c, piv, hlen, hspan, hind, hcomm, hpiv, hzero⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨R, hRval⟩ : ∃ R : Fin m, R.val = r := ⟨⟨r, hr⟩, rfl⟩
    have hRne : ∀ j : Fin m, j.val < r → R ≠ j := by
      intro j hj h
      rw [← h, hRval] at hj
      exact lt_irrefl r hj
    have hlt : ∀ j : Fin m, j.val < r + 1 → j ≠ R → j.val < r := by
      intro j hj hjR
      have hne : j.val ≠ r := fun h => hjR (Fin.ext (h.trans hRval.symm))
      omega
    have hcRpiv : ∀ j : Fin m, j.val < r → c R (piv j) = 0 :=
      fun j hj => hzero R j hj (hRne j hj)
    -- the current row is nonzero, by independence
    obtain ⟨k, hk⟩ : ∃ k, c R k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hind.ne_zero R (funext hcon)
    have hpk : gkLabels (c R) k ≠ 0 := fun h => hk ((gkr_label_eq_zero_iff (c R k)).mp h)
    obtain ⟨G, hGlen, hGred, hGsupp⟩ := gkr_single_pauli_pivot_supported (gkLabels (c R)) k hpk
    have hGavoid : ∀ j : Fin m, j.val < r → ∀ g ∈ G, piv j ∉ gkGateQubits g := by
      intro j hj g hg hmem
      exact hGsupp g hg (piv j) hmem
        ((gkr_label_eq_zero_iff (c R (piv j))).mpr (hcRpiv j hj))
    have hkpiv : ∀ j : Fin m, j.val < r → k ≠ piv j := by
      intro j hj h
      apply hk
      rw [h]
      exact hcRpiv j hj
    -- apply the reducing circuit to every row
    obtain ⟨c', hc'⟩ : ∃ c' : Fin m → Fin n → ZMod 2 × ZMod 2,
        c' = fun i => gkCircLin G (c i) := ⟨_, rfl⟩
    have hc'i : ∀ i, c' i = gkCircLin G (c i) := fun i => by subst hc'; rfl
    have hc'R : c' R = gkZVec k := by
      rw [hc'i, ← gkr_bits_labels (c R), gkCircLin_bits' G 0, hGred]
      exact gkr_bits_zlabel k
    have hc'piv : ∀ j : Fin m, j.val < r → c' j = gkZVec (piv j) := by
      intro j hj
      rw [hc'i, hpiv j hj]
      exact gkCircLin_zvec_of_avoid G (piv j) (hGavoid j hj)
    have hc'loc : ∀ i j : Fin m, j.val < r → c' i (piv j) = c i (piv j) := by
      intro i j hj
      rw [hc'i]
      exact gkCircLin_apply_of_avoid G (c i) (piv j) (hGavoid j hj)
    have hcomm' : ∀ i j, gkSymp (c' i) (c' j) = 0 := by
      intro i j
      rw [hc'i, hc'i, gkSymp_circLin]
      exact hcomm i j
    have hxk : ∀ i, (c' i k).1 = 0 := by
      intro i
      have h := hcomm' R i
      rwa [hc'R, gkSymp_zvec_left] at h
    -- clear the pivot column by adding the pivot row
    obtain ⟨μ, hμ⟩ : ∃ μ : Fin m → ZMod 2,
        μ = fun i => if i = R then 0 else (c' i k).2 := ⟨_, rfl⟩
    have hμR : μ R = 0 := by subst hμ; exact if_pos rfl
    have hμne : ∀ i, i ≠ R → μ i = (c' i k).2 := fun i hi => by subst hμ; exact if_neg hi
    obtain ⟨c'', hc''⟩ : ∃ c'' : Fin m → Fin n → ZMod 2 × ZMod 2,
        c'' = fun i => c' i + μ i • c' R := ⟨_, rfl⟩
    have hc''i : ∀ i, c'' i = c' i + μ i • c' R := fun i => by subst hc''; rfl
    have hc''R : c'' R = c' R := by rw [hc''i, hμR, zero_smul, add_zero]
    obtain ⟨piv', hpiv'⟩ : ∃ piv' : Fin m → Fin n,
        piv' = fun j => if j = R then k else piv j := ⟨_, rfl⟩
    have hpiv'R : piv' R = k := by subst hpiv'; exact if_pos rfl
    have hpiv'ne : ∀ j, j ≠ R → piv' j = piv j := fun j hj => by subst hpiv'; exact if_neg hj
    refine ⟨C ++ G, c'', piv', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- gate count
      rw [List.length_append, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hlen hGlen
    · -- span
      have e1 : Set.range c' = ⇑(gkCircLin G) '' Set.range c := by
        rw [← Set.range_comp]
        subst hc'
        rfl
      have e2 : (Set.range fun i => gkCircLin (C ++ G) (b i)) =
          ⇑(gkCircLin G) '' Set.range fun i => gkCircLin C (b i) := by
        rw [← Set.range_comp]
        congr 1
        funext i
        exact gkCircLin_append C G (b i)
      have h1 : Submodule.span (ZMod 2) (Set.range c') =
          Submodule.span (ZMod 2) (Set.range fun i => gkCircLin (C ++ G) (b i)) := by
        rw [e1, e2, Submodule.span_image, Submodule.span_image, hspan]
      rw [← h1]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, hc''i]
        exact add_mem (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨R, rfl⟩))
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have h : c' i = c'' i - μ i • c'' R := by
          rw [hc''R, hc''i, add_sub_cancel_right]
        rw [SetLike.mem_coe, h]
        exact sub_mem (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨R, rfl⟩))
    · -- independence
      have hind' : LinearIndependent (ZMod 2) c' := by
        subst hc'
        exact hind.map' (gkCircLin G) (LinearMap.ker_eq_bot.mpr (gkCircLin_injective G))
      have h := gkr_linearIndependent_add_smul c' R μ hμR hind'
      subst hc''
      exact h
    · -- commutation
      intro i j
      simp only [hc''i, gkSymp_add_left, gkSymp_add_right, gkSymp_smul_left,
        gkSymp_smul_right, hcomm', mul_zero, add_zero]
    · -- pivot rows
      intro j hj
      by_cases hjR : j = R
      · rw [hjR, hpiv'R, hc''R, hc'R]
      · have hjr := hlt j hj hjR
        have hμj : μ j = 0 := by
          rw [hμne j hjR, hc'piv j hjr, gkr_zvec_ne (piv j) k (hkpiv j hjr), Prod.snd_zero]
        rw [hpiv'ne j hjR, hc''i, hμj, zero_smul, add_zero, hc'piv j hjr]
    · -- cleared pivot columns
      intro i j hj hij
      by_cases hjR : j = R
      · have hiR : i ≠ R := fun h => hij (h.trans hjR.symm)
        rw [hjR, hpiv'R, hc''i, Pi.add_apply, Pi.smul_apply, hc'R, gkr_zvec_self,
          hμne i hiR]
        exact gkr_clear_pivot _ (hxk i)
      · have hjr := hlt j hj hjR
        rw [hpiv'ne j hjR, hc''i, Pi.add_apply, Pi.smul_apply, hc'loc i j hjr,
          hzero i j hjr hij, hc'R, gkr_zvec_ne k (piv j) (Ne.symm (hkpiv j hjr)), smul_zero,
          add_zero]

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
  obtain ⟨C, c, piv, hlen, hspan, -, -, hpiv, hzero⟩ :=
    gkr_reduce_prefix (fun i => gkBits (gens i).2) hComm hIndep m le_rfl
  have hc : c = fun j => gkZVec (piv j) := funext fun j => hpiv j j.2
  have himg : (fun i => gkBits (gkCircuitUpdate C (gens i)).2) =
      fun i => gkCircLin C (gkBits (gens i).2) :=
    funext fun i => (gkCircLin_bits C (gens i)).symm
  have hspanEq :
      Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (gens i)).2) =
        Submodule.span (ZMod 2) (Set.range fun j => gkZVec (piv j)) := by
    calc Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (gens i)).2)
        = Submodule.span (ZMod 2) (Set.range fun i => gkCircLin C (gkBits (gens i).2)) := by
          rw [himg]
      _ = Submodule.span (ZMod 2) (Set.range c) := hspan.symm
      _ = Submodule.span (ZMod 2) (Set.range fun j => gkZVec (piv j)) := by rw [hc]
  refine ⟨C, piv, hlen, ?_, hspanEq, ?_⟩
  · intro i j hij
    by_contra hne
    have h0 := hzero i j j.2 hne
    rw [hpiv i i.2, hij, gkr_zvec_self] at h0
    exact absurd h0 (by decide)
  · intro i j
    have hmem : gkBits (gkCircuitUpdate C (gens i)).2 ∈ gkZTypeSub n := by
      have h1 : gkBits (gkCircuitUpdate C (gens i)).2 ∈
          Submodule.span (ZMod 2) (Set.range fun i => gkBits (gkCircuitUpdate C (gens i)).2) :=
        Submodule.subset_span ⟨i, rfl⟩
      rw [hspanEq] at h1
      exact gkr_zvec_span_le piv h1
    have hx : gkXb ((gkCircuitUpdate C (gens i)).2 j) = 0 := gkZTypeSub_mem.mp hmem j
    exact (gkr_xb_eq_zero_iff _).mp hx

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
  obtain ⟨C, piv, hlen, hinj, hspan, hdiag⟩ := gk_tableau_reduction gens hComm hIndep
  refine ⟨C, hlen, hdiag, fun k => ?_⟩
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hinj k
  rw [hspan]
  exact Submodule.subset_span ⟨j, rfl⟩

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
  obtain ⟨C, hlen, hdiag, hspan⟩ := gk_tableau_reduction_square gens hComm hIndep
  exact ⟨C, hlen, gkStabilizer_tracking C ψ gens hStab, hdiag, hspan⟩

end Coelestis.QuantumInformation
