import Mathlib

open Lean Elab Command Term

/-! Lean 4.33's `lrat_proof` intentionally hides its auxiliary `Sat.Fmla`.
The semantic bridge needs that checked formula, so this command invokes the
same Mathlib elaborator and publishes the formula and its ordinary proof. -/
elab "public_lrat_fmla " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnfText ← unsafe evalTerm String (mkConst ``String) cnf
    let lratText ← unsafe evalTerm String (mkConst ``String) lrat
    let (_, ctx, _, proof) ←
      Mathlib.Tactic.Sat.fromLRATAux cnfText lratText name
    let formulaName := name ++ `formula
    addDecl <| Declaration.defnDecl {
      name := formulaName
      levelParams := []
      type := mkConst ``Sat.Fmla
      value := ctx
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe
    }
    let proofName := name ++ `formulaProof
    addDecl <| Declaration.thmDecl {
      name := proofName
      levelParams := []
      type := mkApp2 (mkConst ``Sat.Fmla.proof)
        (mkConst formulaName) (mkConst ``Sat.Clause.nil)
      value := proof
    }

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-!
# All-even integer monochromatic quantum graph obstruction

Standalone Lean4Web source. It contains the required Formal Conjectures
definitions locally and does not import the Formal Conjectures repository.
-/

-- Required public runtime check for the Lean4Web edition.
-- Atlas omits the version display when building this module as a library.

open scoped Matrix
open scoped NNReal

namespace MonochromaticQuantumGraph

/-- Vertices of $K_N$. -/
abbrev V (N : Nat) := Fin N

/-- Edge label for $K_N$ with endpoint indices in `Fin D`.

We *intend* to build edges only with `u < v` (so undirected edges are represented once),
and our enumeration always pairs the first vertex in an ordered list with a later vertex.
-/
structure EdgeN (N D : Nat) where
  u : V N
  v : V N
  i : Fin D
  j : Fin D
deriving DecidableEq

/-- Weights on edges. -/
abbrev WeightsN (N D : Nat) (α : Type) := EdgeN N D → α

/-- Helper: build an `EdgeN` from endpoints and endpoint indices. -/
def mkEdge {N D : Nat} (u v : V N) (i j : Fin D) : EdgeN N D :=
  ⟨u, v, i, j⟩

/-- Ordered vertex list $[0, 1, \ldots, N-1]$. -/
def vertices : (N : Nat) → List (V N)
  | 0 => []
  | N + 1 =>
      (0 : Fin (N + 1)) :: (vertices N).map Fin.succ

/-
## `allEqual`: "all indices are equal"

We package the property "all indices `ι v` are equal" as a chain condition along a vertex list.

Concretely, `allEqualList ι L` means that the relation `ι v = ι w` holds between adjacent elements
of `L`. We implement this with `List.IsChain`, which is convenient for later reasoning and provides
good simp/decidability support.
-/

/-- Chain-equality along a list of vertices. -/
def allEqualList {N D : Nat} (ι : V N → Fin D) (L : List (V N)) : Prop :=
  List.IsChain (fun v w => ι v = ι w) L

/-- All indices equal on `Fin N` (using the canonical ordered vertex list). -/
def allEqual {N D : Nat} (ι : V N → Fin D) : Prop :=
  allEqualList ι (vertices N)

/-- Instance: `allEqualList ι L` is decidable. -/
instance {N D : Nat} (ι : V N → Fin D) (L : List (V N)) :
    Decidable (allEqualList ι L) := by
  letI : DecidableRel (fun v w : V N => ι v = ι w) := fun v w => inferInstance
  unfold allEqualList
  infer_instance

/-- Instance: `allEqual ι` is decidable. -/
instance {N D : Nat} (ι : V N → Fin D) : Decidable (allEqual ι) := by
  unfold allEqual
  infer_instance

/-
## Perfect matching sum, general `N`

Fix a semiring `α`, a weight function `W : WeightsN N D α`, and an index assignment
`ι : V N → Fin D`. The next definitions compute the sum over perfect matchings of the complete graph
on `N` vertices, where each edge is selected with the endpoint indices given by `ι`.

We define an auxiliary function `pmSumListAux W ι n L` with a decreasing fuel parameter `n`
(used only for termination). In the intended use, we call it with `n = L.length`.

Intuition (when `n = L.length`):

* `n = 0` : the empty matching contributes `1` (empty product).
* `n = 1` : odd number of vertices, so no perfect matchings; value `0`.
* `n = n' + 2` and `L = v :: vs`:
  pair `v` with each `u ∈ vs`, multiply the edge weight by the recursive contribution on the
  remaining vertices `vs.erase u`, and sum over `u`.
-/

/-- Auxiliary perfect-matching sum on a vertex list, using a fuel parameter `n` for termination.

When called as `pmSumListAux W ι L.length L`, this computes the weighted sum over all perfect
matchings on the vertices in `L`. The recursion pairs the head vertex with each later vertex and
recurses on the remaining vertices.

For lists of odd length, there are no perfect matchings and the value is `0`. -/
def pmSumListAux {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) :
    Nat → List (V N) → α
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs =>
      (vs.map (fun u =>
          W (mkEdge v u (ι v) (ι u)) *
            pmSumListAux W ι n (vs.erase u)
        )).sum

/-- Perfect-matching sum on a list: run `pmSumListAux` with `fuel = L.length`. -/
def pmSumList {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) : α :=
  pmSumListAux W ι L.length L

/-- The perfect-matching sum for $K_N$: use the canonical ordered vertex list `vertices N`. -/
def pmSumN {α : Type} [Semiring α] (N D : Nat)
    (W : WeightsN N D α) (ι : V N → Fin D) : α :=
  pmSumList W ι (vertices N)

/-- The monochromatic quantum graph equation system for $K_N$.

For every index assignment $\iota : V_N \to \mathrm{Fin}\, D$, the perfect-matching sum equals $1$
if $\iota$ is constant (monochromatic inherited vertex colouring), and equals $0$ otherwise. -/
def EqSystemN {α : Type} [Semiring α] (N D : Nat) (W : WeightsN N D α) : Prop :=
  ∀ ι : V N → Fin D,
    pmSumN N D W ι =
      (if allEqual ι then (1 : α) else (0 : α))

/- The standalone artifact stops after the shared definitions and
decidability instance; the later FC witness section is not copied here. -/

/-- Instance: `EqSystemN N D W` is decidable when `α` has decidable equality. -/
instance instDecidableEqSystemN {N D : Nat} {α : Type} [Semiring α] [DecidableEq α]
    (W : WeightsN N D α) : Decidable (EqSystemN N D W) :=
  Fintype.decidableForallFintype

end MonochromaticQuantumGraph


/-! ## Inlined module: QuantumLean.RankTwo -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Rank-two cancellation in characteristic two

This file contains the local four-vertex algebraic identity underlying the
vertex-contraction proof for monochromatic quantum graph equation systems.

For functions `P` and `Q`, define the symmetric rank-two edge kernel

`R(a,b) = P(a) * Q(b) + P(b) * Q(a)`.

Over `ZMod 2`, the unsigned perfect-matching sum of `R` on four vertices
vanishes. This is the first checked algebraic kernel of the general
`N ↦ N - 2` contraction.
-/

namespace QuantumLean

/-- The symmetric rank-two edge kernel used in the contraction update. -/
def rankTwo {ι : Type} (P Q : ι → ZMod 2) (a b : ι) : ZMod 2 :=
  P a * Q b + P b * Q a

/--
The unsigned perfect-matching sum of a rank-two kernel on four labelled
vertices vanishes in characteristic two.
-/
theorem rankTwo_four_vertex
    {ι : Type} (P Q : ι → ZMod 2) (a b c d : ι) :
    rankTwo P Q a b * rankTwo P Q c d +
      rankTwo P Q a c * rankTwo P Q b d +
      rankTwo P Q a d * rankTwo P Q b c = 0 := by
  simp only [rankTwo]
  ring_nf
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  simp [htwo]

end QuantumLean


/-! ## Inlined module: QuantumLean.Vertices -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Canonical vertex-list facts

Basic structural lemmas about `MonochromaticQuantumGraph.vertices`. These
lemmas support both the global color sum and the later transport from a
residual vertex list to `Fin (N - 2)`.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

@[simp]
theorem vertices_length : ∀ N : Nat, (vertices N).length = N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih => simp [vertices, ih]

theorem vertices_nodup : ∀ N : Nat, (vertices N).Nodup := by
  intro N
  induction N with
  | zero => simp [vertices]
  | succ N ih =>
      simp only [vertices, List.nodup_cons]
      constructor
      · simp
      · exact ih.map (Fin.succ_injective N)

theorem vertices_eq_finRange : ∀ N : Nat, vertices N = List.finRange N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [vertices, List.finRange_succ, ih]

/-- The canonical vertex list is strictly increasing. -/
theorem vertices_pairwise_lt : ∀ N : Nat, (vertices N).Pairwise (· < ·) := by
  intro N
  induction N with
  | zero => simp [vertices]
  | succ N ih =>
      simp only [vertices, List.pairwise_cons]
      constructor
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        simp
      · rw [List.pairwise_map]
        exact ih.imp (fun hab => Fin.succ_lt_succ_iff.mpr hab)

@[simp]
theorem mem_vertices {N : Nat} (v : V N) : v ∈ vertices N := by
  induction N with
  | zero => exact Fin.elim0 v
  | succ N ih =>
      by_cases hv : v = 0
      · subst v
        simp [vertices]
      · have hpos : 0 < v.val := Nat.pos_of_ne_zero (by
          intro hzero
          apply hv
          exact Fin.ext hzero)
        let w : Fin N := ⟨v.val - 1, by omega⟩
        have hvw : Fin.succ w = v := by
          apply Fin.ext
          simp [w]
          omega
        rw [← hvw]
        simp [vertices, ih w]

/-- The chain-based `allEqual` definition is equivalent to the ordinary
constant-function condition. -/
theorem allEqual_iff_forall_eq {N D : Nat} (ι : V N → Fin D) :
    allEqual ι ↔ ∀ u v, ι u = ι v := by
  constructor
  · intro h u v
    let R : V N → V N → Prop := fun x y => ι x = ι y
    letI : Std.Refl R := ⟨fun _ => rfl⟩
    letI : Trans R R R := ⟨fun hxy hyz => hxy.trans hyz⟩
    have hPairwise : (vertices N).Pairwise R :=
      (show (vertices N).IsChain R from h).pairwise
    have hu := hPairwise.rel_head (mem_vertices u)
    have hv := hPairwise.rel_head (mem_vertices v)
    exact hu.symm.trans hv
  · intro h
    unfold allEqual allEqualList
    induction vertices N with
    | nil => simp
    | cons a L ih =>
        cases L with
        | nil => simp
        | cons b bs =>
            exact List.IsChain.cons_cons (h a b) ih

/-- Chain equality on an arbitrary list is equivalent to pairwise equality
of the colors of all members of that list. -/
theorem allEqualList_iff_forall_mem_eq {N D : Nat}
    (ι : V N → Fin D) (L : List (V N)) :
    allEqualList ι L ↔
      ∀ u ∈ L, ∀ v ∈ L, ι u = ι v := by
  constructor
  · intro h u hu v hv
    let R : V N → V N → Prop := fun x y => ι x = ι y
    letI : Std.Refl R := ⟨fun _ => rfl⟩
    letI : Trans R R R := ⟨fun hxy hyz => hxy.trans hyz⟩
    have hPairwise : L.Pairwise R :=
      (show L.IsChain R from h).pairwise
    have hu' := hPairwise.rel_head hu
    have hv' := hPairwise.rel_head hv
    exact hu'.symm.trans hv'
  · intro h
    unfold allEqualList
    induction L with
    | nil => simp
    | cons a L ih =>
        cases L with
        | nil => simp
        | cons b bs =>
            apply List.IsChain.cons_cons
            · exact h a (by simp) b (by simp)
            · apply ih
              intro u hu v hv
              exact h u (by simp [hu]) v (by simp [hv])

end QuantumLean


/-! ## Inlined module: QuantumLean.MatchingSum -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Rank-two cancellation for the existing perfect-matching sum

This file connects `QuantumLean.rankTwo_four_vertex` to the recursive
`MonochromaticQuantumGraph.pmSumList` definition used by Formal Conjectures.

The main result, `pmSumList_rankTwo_zero_of_even_length`, says that the
perfect-matching sum of a pure symmetric rank-two kernel vanishes on every
nodup vertex list of even length at least four. The proof is a strong
induction: length four is the algebraic identity from `QuantumLean.RankTwo`,
and every larger matching sum recurses to lists two vertices shorter.

This module imports only the Formal Conjectures statement definitions. It does
not import the `N = 6`, `D = 3` LRAT proof artifact.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Regard a rank-two kernel on vertices as a quantum-graph weight function.
The color labels on an edge are deliberately ignored. -/
def rankTwoVertexWeights {N D : Nat} (P Q : V N → ZMod 2) :
    WeightsN N D (ZMod 2) :=
  fun e => rankTwo P Q e.u e.v

/-- The color-sensitive rank-two update used in the contraction. -/
def rankTwoColorWeights {N D : Nat}
    (P Q : V N → Fin D → ZMod 2) : WeightsN N D (ZMod 2) :=
  fun e => P e.u e.i * Q e.v e.j + P e.v e.j * Q e.u e.i

/-- Pointwise addition of two quantum-graph weight functions. -/
def addWeights {N D : Nat} (W R : WeightsN N D (ZMod 2)) :
    WeightsN N D (ZMod 2) :=
  fun e => W e + R e

@[simp]
theorem addWeights_apply {N D : Nat} (W R : WeightsN N D (ZMod 2))
    (e : EdgeN N D) :
    addWeights W R e = W e + R e := by
  rfl

/-- The existing recursive matching sum agrees with the four-vertex rank-two
identity on a nodup list of four vertices. -/
theorem pmSumList_rankTwo_four {N D : Nat} (P Q : V N → ZMod 2)
    (ι : V N → Fin D) (a b c d : V N) (h : [a, b, c, d].Nodup) :
    pmSumList (rankTwoVertexWeights (D := D) P Q) ι [a, b, c, d] = 0 := by
  have hbc : b ≠ c := by
    rintro rfl
    simp at h
  have hbd : b ≠ d := by
    rintro rfl
    simp at h
  have hcd : c ≠ d := by
    rintro rfl
    simp at h
  have hbc' : (b == c) = false := beq_eq_false_iff_ne.mpr hbc
  have hbd' : (b == d) = false := beq_eq_false_iff_ne.mpr hbd
  have hcd' : (c == d) = false := beq_eq_false_iff_ne.mpr hcd
  have heb : [b, c, d].erase b = [c, d] := by simp
  have hec : [b, c, d].erase c = [b, d] := by
    simp [List.erase, hbc']
  have hed : [b, c, d].erase d = [b, c] := by
    simp [List.erase, hbd', hcd']
  simp only [pmSumList, List.length_cons, List.length_nil]
  simp only [pmSumListAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [heb, hec, hed]
  simp only [pmSumListAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rankTwoVertexWeights, mkEdge, mul_one, add_zero]
  simpa [add_assoc] using rankTwo_four_vertex P Q a b c d

/-- A pure symmetric rank-two kernel has zero perfect-matching sum on every
nodup vertex list of even length at least four. -/
theorem pmSumList_rankTwo_zero_of_even_length {N D : Nat}
    (P Q : V N → ZMod 2) (ι : V N → Fin D)
    (L : List (V N)) (hL : L.Nodup) (hEven : Even L.length)
    (hFour : 4 ≤ L.length) :
    pmSumList (rankTwoVertexWeights (D := D) P Q) ι L = 0 := by
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      by_cases hn4 : n = 4
      · have hLengthFour : L.length = 4 := hn.trans hn4
        obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hLengthFour
        exact pmSumList_rankTwo_four P Q ι a b c d hL
      · obtain ⟨k, hk⟩ := hEven
        have hSix : 6 ≤ L.length := by omega
        cases L with
        | nil => simp at hSix
        | cons v vs =>
            cases vs with
            | nil => simp at hSix
            | cons u us =>
                have hTailNodup : (u :: us).Nodup := hL.tail
                simp only [pmSumList, List.length_cons, pmSumListAux]
                apply List.sum_eq_zero
                intro term hTerm
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
                let rest := (u :: us).erase x
                have hRestLength : rest.length = us.length := by
                  have := List.length_erase_add_one hx
                  dsimp [rest]
                  simp only [List.length_cons] at this
                  omega
                have hRestNodup : rest.Nodup := by
                  exact hTailNodup.erase x
                have hRestEven : Even rest.length := by
                  refine ⟨k - 1, ?_⟩
                  simp only [List.length_cons] at hn hk
                  omega
                have hRestFour : 4 ≤ rest.length := by
                  simp only [List.length_cons] at hSix
                  omega
                have hRestLt : rest.length < n := by
                  simp only [List.length_cons] at hn
                  omega
                have hZero :
                    pmSumList (rankTwoVertexWeights (D := D) P Q) ι rest = 0 :=
                  ih rest.length hRestLt rest hRestNodup hRestEven hRestFour rfl
                simp only [pmSumList] at hZero
                rw [hRestLength] at hZero
                exact mul_eq_zero_of_right _ hZero

/-- Once a coloring is fixed, the color-sensitive rank-two weights and the
corresponding vertex-only rank-two weights give the same recursive matching
sum. -/
theorem pmSumListAux_rankTwoColor_eq_vertex {N D : Nat}
    (P Q : V N → Fin D → ZMod 2) (ι : V N → Fin D) :
    ∀ n L,
      pmSumListAux (rankTwoColorWeights P Q) ι n L =
        pmSumListAux
          (rankTwoVertexWeights
            (fun u => P u (ι u)) (fun u => Q u (ι u))) ι n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro L
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              cases L with
              | nil => rfl
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      simp only [pmSumListAux, rankTwoColorWeights,
                        rankTwoVertexWeights, rankTwo, mkEdge, ih n (by omega)]

/-- The pure color-sensitive rank-two update also vanishes after a coloring is
fixed, because it specializes to `rankTwoVertexWeights`. -/
theorem pmSumList_rankTwoColor_zero_of_even_length {N D : Nat}
    (P Q : V N → Fin D → ZMod 2) (ι : V N → Fin D)
    (L : List (V N)) (hL : L.Nodup) (hEven : Even L.length)
    (hFour : 4 ≤ L.length) :
    pmSumList (rankTwoColorWeights P Q) ι L = 0 := by
  let Pι : V N → ZMod 2 := fun u => P u (ι u)
  let Qι : V N → ZMod 2 := fun u => Q u (ι u)
  have hZero :=
    pmSumList_rankTwo_zero_of_even_length Pι Qι ι L hL hEven hFour
  unfold pmSumList at hZero ⊢
  rw [pmSumListAux_rankTwoColor_eq_vertex P Q ι]
  simpa [Pι, Qι] using hZero

/-- Fuel-free head expansion of the existing recursive matching sum. -/
theorem pmSumList_cons {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D)
    (v : V N) (vs : List (V N)) :
    pmSumList W ι (v :: vs) =
      (vs.map (fun x =>
        W (mkEdge v x (ι v) (ι x)) *
          pmSumList W ι (vs.erase x))).sum := by
  cases vs with
  | nil => rfl
  | cons u us =>
      simp only [pmSumList, List.length_cons, pmSumListAux]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have hLength : ((u :: us).erase x).length = us.length := by
        have hErase := List.length_erase_add_one hx
        simp only [List.length_cons] at hErase
        omega
      rw [hLength]

end QuantumLean


/-! ## Inlined module: QuantumLean.Pivot -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Pivot-edge extraction over `ZMod 2`

This file begins the pivot part of the contraction proof. It defines the
all-color edge sum and proves the local extraction lemma: if a recursive
perfect-matching sum on a nontrivial list is one, then one of the edges from
the head vertex has weight one.

The remaining global step will show that summing all `EqSystemN` equations
turns the all-color edge-sum weighting into such a matching sum of value one.
-/

open scoped BigOperators
open MonochromaticQuantumGraph

namespace QuantumLean

/-- Sum all nine color pairs on a fixed edge. The output has one dummy color,
because the resulting edge weight no longer depends on a coloring. -/
def colorSumWeights {N : Nat} (W : WeightsN N 3 (ZMod 2)) :
    WeightsN N 1 (ZMod 2) :=
  fun e => ∑ i : Fin 3, ∑ j : Fin 3, W (mkEdge e.u e.v i j)

/-- Constant colorings are parameterized by their unique color when there is
at least one vertex. -/
def constantColoringEquiv {N D : Nat} (hN : 0 < N) :
    {ι : V N → Fin D // allEqual ι} ≃ Fin D where
  toFun ι := ι.1 ⟨0, hN⟩
  invFun c := ⟨fun _ => c, (allEqual_iff_forall_eq _).2 fun _ _ => rfl⟩
  left_inv ι := by
    apply Subtype.ext
    funext v
    exact ((allEqual_iff_forall_eq ι.1).1 ι.2 v ⟨0, hN⟩).symm
  right_inv _ := rfl

/-- The subtype represented by a filtered universe finset is equivalent to
the ordinary property subtype. -/
def filterSubtypeEquiv {α : Type} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    ↥(Finset.univ.filter p) ≃ {x : α // p x} where
  toFun x := ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  invFun x := ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over `ZMod 2`, the sum of the three monochromatic right-hand sides is one. -/
theorem sum_allEqual_indicator_zmod2 (N : Nat) (hN : 0 < N) :
    (∑ ι : V N → Fin 3,
      if allEqual ι then (1 : ZMod 2) else 0) = 1 := by
  classical
  rw [← Finset.sum_filter]
  have hCard :
      (Finset.univ.filter (fun ι : V N → Fin 3 => allEqual ι)).card = 3 := by
    calc
      (Finset.univ.filter (fun ι : V N → Fin 3 => allEqual ι)).card =
          Fintype.card {ι : V N → Fin 3 // allEqual ι} := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              (filterSubtypeEquiv (fun ι : V N → Fin 3 => allEqual ι))
      _ = Fintype.card (Fin 3) :=
        Fintype.card_congr (constantColoringEquiv hN)
      _ = 3 := Fintype.card_fin 3
  rw [Finset.sum_const, hCard]
  decide

/-- Summing every equation of a three-color `EqSystemN` gives total
perfect-matching sum one. -/
theorem sum_pmSumN_eq_one_of_eqSystem {N : Nat}
    (W : WeightsN N 3 (ZMod 2)) (hW : EqSystemN N 3 W) (hN : 0 < N) :
    (∑ ι : V N → Fin 3, pmSumN N 3 W ι) = 1 := by
  calc
    (∑ ι : V N → Fin 3, pmSumN N 3 W ι) =
        ∑ ι : V N → Fin 3,
          if allEqual ι then (1 : ZMod 2) else 0 := by
            apply Finset.sum_congr rfl
            intro ι _
            exact hW ι
    _ = 1 := sum_allEqual_indicator_zmod2 N hN

/-- Split a finite sum over functions at one coordinate and factor a product
whose two factors depend on disjoint pieces of the function. -/
theorem sum_fun_splitAt_mul {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] (v : α) (A : β → ZMod 2)
    (G : ({x : α // x ≠ v} → β) → ZMod 2) :
    (∑ f : α → β, A (f v) * G (fun x => f x)) =
      (∑ a : β, A a) * ∑ g : {x : α // x ≠ v} → β, G g := by
  rw [← (Equiv.funSplitAt v β).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.funSplitAt_symm_apply]
  have hrest :
      ∀ (a : β) (g : {x : α // x ≠ v} → β),
        (fun x : {x : α // x ≠ v} =>
          if h : (x : α) = v then a else g ⟨x, h⟩) = g := by
    intro a g
    funext x
    rw [dif_neg x.2]
  simp_rw [hrest]
  simp only [dif_pos trivial]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- Two-coordinate version of `sum_fun_splitAt_mul`. The residual function is
indexed by the nested subtype obtained after removing `v` and then `u`. -/
theorem sum_fun_splitAt_two_mul
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (v u : α) (hvu : u ≠ v) (A : β → β → ZMod 2)
    (G : ({x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} → β) → ZMod 2) :
    (∑ f : α → β,
      A (f v) (f u) * G (fun x => f x.1.1)) =
      (∑ a : β, ∑ b : β, A a b) *
        ∑ g : {x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} → β, G g := by
  rw [← (Equiv.funSplitAt v β).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.funSplitAt_symm_apply]
  simp only [dif_pos trivial]
  have hu :
      ∀ (a : β) (g : {x : α // x ≠ v} → β),
        (if h : u = v then a else g ⟨u, h⟩) = g ⟨u, hvu⟩ := by
    intro a g
    rw [dif_neg hvu]
  simp_rw [hu]
  have hrestTwo :
      ∀ (a : β) (g : {x : α // x ≠ v} → β),
        (fun x : {x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} =>
          if h : (x.1 : α) = v then a else g ⟨x.1, h⟩) =
            fun x => g x.1 := by
    intro a g
    funext x
    rw [dif_neg x.1.2]
  simp_rw [hrestTwo]
  have hinner :
      ∀ a : β,
        (∑ g : {x : α // x ≠ v} → β,
          A a (g ⟨u, hvu⟩) * G (fun x => g x)) =
          (∑ b : β, A a b) *
            ∑ g : {x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} → β, G g := by
    intro a
    exact sum_fun_splitAt_mul
      (⟨u, hvu⟩ : {x : α // x ≠ v}) (A a) G
  simp_rw [hinner]
  rw [← Finset.sum_mul]

/-- The recursive matching sum depends only on the colors of vertices that
occur in its current list. -/
theorem pmSumListAux_coloring_congr {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (ι κ : V N → Fin D) :
    ∀ n L, (∀ v ∈ L, ι v = κ v) →
      pmSumListAux W ι n L = pmSumListAux W κ n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro L hColor
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              cases L with
              | nil => rfl
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      simp only [pmSumListAux]
                      apply congrArg List.sum
                      apply List.map_congr_left
                      intro x hx
                      rw [hColor v (by simp), hColor x (by simp [hx])]
                      congr 1
                      apply ih n (by omega)
                      intro y hy
                      apply hColor y
                      simp only [List.mem_cons]
                      right
                      simpa only [List.mem_cons] using List.mem_of_mem_erase hy

/-- `pmSumList` version of `pmSumListAux_coloring_congr`. -/
theorem pmSumList_coloring_congr {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (ι κ : V N → Fin D)
    (L : List (V N)) (hColor : ∀ v ∈ L, ι v = κ v) :
    pmSumList W ι L = pmSumList W κ L := by
  unfold pmSumList
  exact pmSumListAux_coloring_congr W ι κ L.length L hColor

/-- Factor a two-coordinate edge term out of a sum over all three-color
functions when the other factor is insensitive to those two coordinates. -/
theorem sum_mul_of_invariant_two
    {α : Type} [Fintype α] [DecidableEq α]
    (v u : α) (hvu : u ≠ v)
    (A : Fin 3 → Fin 3 → ZMod 2)
    (B : (α → Fin 3) → ZMod 2)
    (hB : ∀ f κ : α → Fin 3,
      (∀ y, y ≠ v → y ≠ u → f y = κ y) → B f = B κ) :
    (∑ f : α → Fin 3, A (f v) (f u) * B f) =
      (∑ a : Fin 3, ∑ b : Fin 3, A a b) *
        ∑ f : α → Fin 3, B f := by
  let u' : {y : α // y ≠ v} := ⟨u, hvu⟩
  let extend :
      ({x : {y : α // y ≠ v} // x ≠ u'} → Fin 3) → α → Fin 3 :=
    fun g =>
      (Equiv.funSplitAt v (Fin 3)).symm
        (0, (Equiv.funSplitAt u' (Fin 3)).symm (0, g))
  let restrict :
      (α → Fin 3) → ({x : {y : α // y ≠ v} // x ≠ u'} → Fin 3) :=
    fun f x => f x.1.1
  let G :
      ({x : {y : α // y ≠ v} // x ≠ u'} → Fin 3) → ZMod 2 :=
    fun g => B (extend g)
  have hExtend :
      ∀ (f : α → Fin 3) y, y ≠ v → y ≠ u →
        f y = extend (restrict f) y := by
    intro f y hyv hyu
    simp [extend, restrict, u', Equiv.funSplitAt_symm_apply, hyv, hyu]
  have hBG : ∀ f : α → Fin 3, B f = G (restrict f) := by
    intro f
    exact hB f (extend (restrict f)) (hExtend f)
  have hFactor :
      (∑ _a : Fin 3, ∑ _b : Fin 3, (1 : ZMod 2)) = 1 := by
    decide
  have hFullResidual :
      (∑ f : α → Fin 3, B f) =
        ∑ g : {x : {y : α // y ≠ v} // x ≠ u'} → Fin 3, G g := by
    calc
      (∑ f : α → Fin 3, B f) =
          ∑ f : α → Fin 3, G (restrict f) := by
            apply Finset.sum_congr rfl
            intro f _
            exact hBG f
      _ = ∑ f : α → Fin 3, (1 : ZMod 2) * G (restrict f) := by simp
      _ = (∑ _a : Fin 3, ∑ _b : Fin 3, (1 : ZMod 2)) *
          ∑ g : {x : {y : α // y ≠ v} // x ≠ u'} → Fin 3, G g := by
            exact sum_fun_splitAt_two_mul v u hvu (fun _ _ => 1) G
      _ = ∑ g : {x : {y : α // y ≠ v} // x ≠ u'} → Fin 3, G g := by
            rw [hFactor, one_mul]
  calc
    (∑ f : α → Fin 3, A (f v) (f u) * B f) =
        ∑ f : α → Fin 3, A (f v) (f u) * G (restrict f) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [hBG f]
    _ = (∑ a : Fin 3, ∑ b : Fin 3, A a b) *
        ∑ g : {x : {y : α // y ≠ v} // x ≠ u'} → Fin 3, G g := by
          exact sum_fun_splitAt_two_mul v u hvu A G
    _ = (∑ a : Fin 3, ∑ b : Fin 3, A a b) *
        ∑ f : α → Fin 3, B f := by
          rw [hFullResidual]

/-- Commute a finite sum over an ambient type with a list sum. -/
theorem sum_list_map_sum_comm {α β : Type} [Fintype α]
    (F : α → β → ZMod 2) (L : List β) :
    (∑ a : α, (L.map (F a)).sum) =
      (L.map (fun b => ∑ a : α, F a b)).sum := by
  induction L with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The number of three-colorings of `Fin N` is odd. -/
theorem sum_one_colorings_zmod2 (N : Nat) :
    (∑ _ : V N → Fin 3, (1 : ZMod 2)) = 1 := by
  rw [Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one]
  have hthree : (3 : ZMod 2) = 1 := by decide
  simp [hthree]

/-- Summing the recursive matching sum over every three-coloring is the same
as replacing every edge weight by its all-color sum. -/
theorem sum_pmSumList_eq_colorSum {N : Nat}
    (W : WeightsN N 3 (ZMod 2)) (L : List (V N)) (hL : L.Nodup) :
    (∑ ι : V N → Fin 3, pmSumList W ι L) =
      pmSumList (colorSumWeights W) (fun _ => 0) L := by
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      cases L with
      | nil =>
          simp only [pmSumList, List.length_nil, pmSumListAux]
          exact sum_one_colorings_zmod2 N
      | cons v vs =>
          cases vs with
          | nil =>
              simp [pmSumList, pmSumListAux]
          | cons u us =>
              have hTailNodup : (u :: us).Nodup := hL.tail
              have hvNotTail : v ∉ u :: us := (List.nodup_cons.mp hL).1
              simp only [pmSumList, List.length_cons, pmSumListAux]
              rw [sum_list_map_sum_comm]
              apply congrArg List.sum
              apply List.map_congr_left
              intro x hx
              have hxv : x ≠ v := by
                intro hxv
                subst x
                exact hvNotTail hx
              let rest := (u :: us).erase x
              have hRestLength : rest.length = us.length := by
                have hErase := List.length_erase_add_one hx
                dsimp [rest]
                simp only [List.length_cons] at hErase
                omega
              have hRestNodup : rest.Nodup := hTailNodup.erase x
              have hRestLt : rest.length < n := by
                simp only [List.length_cons] at hn
                omega
              have hIH :
                  (∑ ι : V N → Fin 3, pmSumList W ι rest) =
                    pmSumList (colorSumWeights W) (fun _ => 0) rest :=
                ih rest.length hRestLt rest hRestNodup rfl
              simp only [pmSumList] at hIH
              rw [hRestLength] at hIH
              have hInvariant :
                  ∀ f κ : V N → Fin 3,
                    (∀ y, y ≠ v → y ≠ x → f y = κ y) →
                      pmSumListAux W f us.length rest =
                        pmSumListAux W κ us.length rest := by
                intro f κ hColor
                apply pmSumListAux_coloring_congr W f κ us.length rest
                intro y hy
                apply hColor y
                · intro hyv
                  subst y
                  exact hvNotTail (List.erase_subset hy)
                · exact (hTailNodup.mem_erase_iff.mp hy).1
              have hFactor :=
                sum_mul_of_invariant_two v x hxv
                  (fun a b => W (mkEdge v x a b))
                  (fun ι => pmSumListAux W ι us.length rest)
                  hInvariant
              rw [hIH] at hFactor
              simpa [colorSumWeights, mkEdge] using hFactor

/-- The all-color-sum weighting has total matching sum one whenever the
original weights satisfy the three-color equation system. -/
theorem pmSumN_colorSum_eq_one_of_eqSystem {N : Nat}
    (W : WeightsN N 3 (ZMod 2)) (hW : EqSystemN N 3 W) (hN : 0 < N) :
    pmSumN N 1 (colorSumWeights W) (fun _ => 0) = 1 := by
  have hTotal := sum_pmSumN_eq_one_of_eqSystem W hW hN
  unfold pmSumN at hTotal ⊢
  rw [sum_pmSumList_eq_colorSum W (vertices N) (vertices_nodup N)] at hTotal
  exact hTotal

/-- The only nonzero element of `ZMod 2` is one. -/
theorem zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  apply ZMod.val_injective 2
  have hne : x.val ≠ 0 := by
    intro hval
    apply hx
    exact (ZMod.val_eq_zero x).1 hval
  have hlt : x.val < 2 := x.val_lt
  change x.val = 1
  omega

/-- If a finite list of `ZMod 2` elements sums to one, some entry is one. -/
theorem list_exists_eq_one_of_sum_eq_one (L : List (ZMod 2))
    (hSum : L.sum = 1) :
    ∃ x ∈ L, x = 1 := by
  have hNonzero : ∃ x ∈ L, x ≠ 0 := by
    by_contra h
    push_neg at h
    have hZero : L.sum = 0 := List.sum_eq_zero h
    rw [hSum] at hZero
    norm_num at hZero
  obtain ⟨x, hxL, hx⟩ := hNonzero
  exact ⟨x, hxL, zmod2_eq_one_of_ne_zero x hx⟩

/-- A value-one matching sum exposes a value-one edge incident to its head
vertex. This is the final local extraction step after the global color sum has
been rewritten as a matching sum for `colorSumWeights`. -/
theorem exists_head_weight_one_of_pmSumList_eq_one {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (ι : V N → Fin D)
    (v u : V N) (us : List (V N))
    (hSum : pmSumList W ι (v :: u :: us) = 1) :
    ∃ x ∈ u :: us, W (mkEdge v x (ι v) (ι x)) = 1 := by
  simp only [pmSumList, List.length_cons, pmSumListAux] at hSum
  obtain ⟨term, hTerm, hTermOne⟩ :=
    list_exists_eq_one_of_sum_eq_one _ hSum
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
  refine ⟨x, hx, zmod2_eq_one_of_ne_zero _ ?_⟩
  intro hEdge
  simp [hEdge] at hTermOne

/-- Every three-color equation-system solution over `ZMod 2` has a pivot edge
whose sum over all nine color pairs is one. -/
theorem exists_colorSum_pivot_of_eqSystem {N : Nat}
    (W : WeightsN N 3 (ZMod 2)) (hW : EqSystemN N 3 W) (hN : 2 ≤ N) :
    ∃ v x : V N, v ≠ x ∧
      (∑ i : Fin 3, ∑ j : Fin 3, W (mkEdge v x i j)) = 1 := by
  have hTotal :=
    pmSumN_colorSum_eq_one_of_eqSystem W hW (by omega)
  unfold pmSumN at hTotal
  have hLength : (vertices N).length = N := vertices_length N
  cases hVertices : vertices N with
  | nil =>
      rw [hVertices] at hLength
      simp at hLength
      omega
  | cons v vs =>
      cases hTail : vs with
      | nil =>
          rw [hVertices, hTail] at hLength
          simp at hLength
          omega
      | cons u us =>
          rw [hVertices, hTail] at hTotal
          obtain ⟨x, hx, hxOne⟩ :=
            exists_head_weight_one_of_pmSumList_eq_one
              (colorSumWeights W) (fun _ => 0) v u us hTotal
          have hListNodup : (v :: u :: us).Nodup := by
            simpa [hVertices, hTail] using vertices_nodup N
          have hvx : v ≠ x := by
            intro hvx
            subst x
            exact (List.nodup_cons.mp hListNodup).1 hx
          refine ⟨v, x, hvx, ?_⟩
          simpa [colorSumWeights, mkEdge] using hxOne

/-- For a graph with `n + 2` vertices, the pivot can be chosen incident to
the canonical first vertex `0`. -/
theorem exists_colorSum_pivot_zero {n : Nat}
    (W : WeightsN (n + 2) 3 (ZMod 2)) (hW : EqSystemN (n + 2) 3 W) :
    ∃ x : V (n + 2), x ≠ 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, W (mkEdge 0 x i j)) = 1 := by
  have hTotal :=
    pmSumN_colorSum_eq_one_of_eqSystem W hW (by omega)
  unfold pmSumN at hTotal
  simp only [vertices, List.map_cons] at hTotal
  obtain ⟨x, hx, hxOne⟩ :=
    exists_head_weight_one_of_pmSumList_eq_one
      (colorSumWeights W) (fun _ => 0)
      (0 : V (n + 2)) (1 : V (n + 2))
      ((vertices n).map Fin.succ |>.map Fin.succ) hTotal
  have hx0 : x ≠ 0 := by
    intro hx0
    subst x
    simp at hx
  exact ⟨x, hx0, by simpa [colorSumWeights, mkEdge] using hxOne⟩

end QuantumLean


/-! ## Inlined module: QuantumLean.Contraction -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Contraction data

Definitions for the characteristic-two vertex contraction after choosing the
canonical first vertex `0` and a pivot partner `q`.

`orderedWeight` evaluates an undirected colored edge in canonical vertex
order. This is needed because the Formal Conjectures weight type itself does
not impose an endpoint-symmetry equation.

The central matching identity for `contractedWeights` is proved in subsequent
theorems; this file first fixes its exact Lean interface and the residual
vertex-list invariants.
-/

open scoped BigOperators
open MonochromaticQuantumGraph

namespace QuantumLean

/-- Evaluate a colored edge after sorting its endpoints. If the endpoints
coincide, return zero; loops never occur in a perfect matching. -/
def orderedWeight {N D : Nat} (W : WeightsN N D (ZMod 2))
    (u v : V N) (i j : Fin D) : ZMod 2 :=
  if u < v then W (mkEdge u v i j)
  else if v < u then W (mkEdge v u j i)
  else 0

@[simp]
theorem orderedWeight_of_lt {N D : Nat} (W : WeightsN N D (ZMod 2))
    (u v : V N) (i j : Fin D) (h : u < v) :
    orderedWeight W u v i j = W (mkEdge u v i j) := by
  simp [orderedWeight, h]

@[simp]
theorem orderedWeight_of_gt {N D : Nat} (W : WeightsN N D (ZMod 2))
    (u v : V N) (i j : Fin D) (h : v < u) :
    orderedWeight W u v i j = W (mkEdge v u j i) := by
  have hnot : ¬u < v := not_lt_of_ge (le_of_lt h)
  simp [orderedWeight, h, hnot]

@[simp]
theorem orderedWeight_self {N D : Nat} (W : WeightsN N D (ZMod 2))
    (u : V N) (i j : Fin D) :
    orderedWeight W u u i j = 0 := by
  simp [orderedWeight]

/-- Sum the pivot-end color while retaining the color at the other endpoint. -/
def pivotProfile {N : Nat} (W : WeightsN N 3 (ZMod 2))
    (p u : V N) (i : Fin 3) : ZMod 2 :=
  ∑ a : Fin 3, orderedWeight W p u a i

@[simp]
theorem pivotProfile_zero_of_pos {n : Nat}
    (W : WeightsN (n + 1) 3 (ZMod 2)) (u : V (n + 1)) (i : Fin 3)
    (h : (0 : V (n + 1)) < u) :
    pivotProfile W 0 u i = ∑ a : Fin 3, W (mkEdge 0 u a i) := by
  simp [pivotProfile, h]

/-- Rank-two updated weights associated with pivot vertices `0` and `q`. -/
def contractedWeights {n : Nat} (W : WeightsN (n + 2) 3 (ZMod 2))
    (q : V (n + 2)) : WeightsN (n + 2) 3 (ZMod 2) :=
  addWeights W
    (rankTwoColorWeights (pivotProfile W 0) (pivotProfile W q))

@[simp]
theorem contractedWeights_apply {n : Nat}
    (W : WeightsN (n + 2) 3 (ZMod 2))
    (q : V (n + 2)) (e : EdgeN (n + 2) 3) :
    contractedWeights W q e =
      W e +
        (pivotProfile W 0 e.u e.i * pivotProfile W q e.v e.j +
          pivotProfile W 0 e.v e.j * pivotProfile W q e.u e.i) := by
  rfl

/-- Update a full coloring with the two colors assigned to the pivot ends. -/
def setPivotColors {n : Nat} (ι : V (n + 2) → Fin 3) (q : V (n + 2))
    (a b : Fin 3) : V (n + 2) → Fin 3 :=
  Function.update (Function.update ι 0 a) q b

/-- Delete the two pivot vertices from the canonical ordered vertex list. -/
def residualVertices {n : Nat} (q : V (n + 2)) : List (V (n + 2)) :=
  ((vertices (n + 2)).erase 0).erase q

theorem residualVertices_nodup {n : Nat} (q : V (n + 2)) :
    (residualVertices q).Nodup := by
  exact ((vertices_nodup (n + 2)).erase 0).erase q

theorem residualVertices_pairwise_lt {n : Nat} (q : V (n + 2)) :
    (residualVertices q).Pairwise (· < ·) := by
  exact ((vertices_pairwise_lt (n + 2)).erase 0).erase q

theorem zero_not_mem_residualVertices {n : Nat} (q : V (n + 2)) :
    (0 : V (n + 2)) ∉ residualVertices q := by
  intro h
  have hFirst :
      (0 : V (n + 2)) ∈ (vertices (n + 2)).erase 0 :=
    List.erase_subset h
  exact ((vertices_nodup (n + 2)).mem_erase_iff.mp hFirst).1 rfl

theorem pivot_not_mem_residualVertices {n : Nat} (q : V (n + 2)) :
    q ∉ residualVertices q := by
  intro h
  exact
    ((((vertices_nodup (n + 2)).erase 0).mem_erase_iff.mp h).1 rfl)

/-- The canonical list can be reordered by moving `0` and then `q` to the
front, leaving exactly `residualVertices q`. -/
theorem vertices_perm_zero_pivot_residual {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) :
    (vertices (n + 2)).Perm (0 :: q :: residualVertices q) := by
  have hZero :
      (vertices (n + 2)).Perm
        (0 :: (vertices (n + 2)).erase 0) :=
    List.perm_cons_erase (mem_vertices 0)
  have hQMem : q ∈ (vertices (n + 2)).erase 0 :=
    (vertices_nodup (n + 2)).mem_erase_iff.mpr
      ⟨hq, mem_vertices q⟩
  have hQ :
      ((vertices (n + 2)).erase 0).Perm
        (q :: residualVertices q) := by
    exact List.perm_cons_erase hQMem
  exact hZero.trans (hQ.cons 0)

@[simp]
theorem residualVertices_length {n : Nat} (q : V (n + 2))
    (hq : q ≠ 0) :
    (residualVertices q).length = n := by
  have hZeroMem : (0 : V (n + 2)) ∈ vertices (n + 2) := mem_vertices 0
  have hFirst := List.length_erase_add_one hZeroMem
  have hQMem : q ∈ (vertices (n + 2)).erase 0 :=
    (vertices_nodup (n + 2)).mem_erase_iff.mpr ⟨hq, mem_vertices q⟩
  have hSecond := List.length_erase_add_one hQMem
  unfold residualVertices
  simp only [vertices_length] at hFirst
  omega

end QuantumLean


/-! ## Inlined module: QuantumLean.MarkedMatching -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Perfect matchings with a marked class of edges

`markedPmSumListAux W R ι k n L` is the part of the matching expansion which
uses exactly `k` edges from `R` and all remaining edges from `W`.  The fuel
recursion deliberately mirrors Formal Conjectures' `pmSumListAux`.

This is the bookkeeping layer for the general identity

`pmSumList (W + R) = Σ k, markedPmSumList W R k`.

For a rank-two `R`, the later cancellation theorem will show that every
summand with `k ≥ 2` is zero in characteristic two.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Matching sum using exactly `k` marked (`R`) edges. -/
def markedPmSumListAux {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) :
    Nat → Nat → List (V N) → α
  | k, 0, _ => if k = 0 then 1 else 0
  | _, 1, _ => 0
  | k, _ + 2, [] => if k = 0 then 1 else 0
  | _, _ + 2, [_] => 0
  | 0, n + 2, v :: vs =>
      (vs.map (fun u =>
        W (mkEdge v u (ι v) (ι u)) *
          markedPmSumListAux W R ι 0 n (vs.erase u))).sum
  | k + 1, n + 2, v :: vs =>
      (vs.map (fun u =>
        W (mkEdge v u (ι v) (ι u)) *
            markedPmSumListAux W R ι (k + 1) n (vs.erase u) +
          R (mkEdge v u (ι v) (ι u)) *
            markedPmSumListAux W R ι k n (vs.erase u))).sum

/-- Fuel-free wrapper for the exactly-`k` marked-edge matching sum. -/
def markedPmSumList {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D)
    (k : Nat) (L : List (V N)) : α :=
  markedPmSumListAux W R ι k L.length L

/-- The zero-marked-edge part is the ordinary matching sum for `W`. -/
theorem markedPmSumListAux_zero {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) :
    ∀ n L,
      markedPmSumListAux W R ι 0 n L = pmSumListAux W ι n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro L
      cases n with
      | zero => simp [markedPmSumListAux, pmSumListAux]
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              cases L with
              | nil => simp [markedPmSumListAux, pmSumListAux]
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      simp only [markedPmSumListAux, pmSumListAux]
                      apply congrArg List.sum
                      apply List.map_congr_left
                      intro x hx
                      rw [ih n (by omega)]

@[simp]
theorem markedPmSumList_zero {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D)
    (L : List (V N)) :
    markedPmSumList W R ι 0 L = pmSumList W ι L := by
  unfold markedPmSumList pmSumList
  exact markedPmSumListAux_zero W R ι L.length L

/-- A positive number of marked edges cannot occur in the empty matching. -/
@[simp]
theorem markedPmSumList_nil_succ {α : Type} [Semiring α] {N D k : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) :
    markedPmSumList W R ι (k + 1) [] = 0 := by
  rfl

/-- No matching, marked or otherwise, exists on a singleton list. -/
@[simp]
theorem markedPmSumList_singleton {α : Type} [Semiring α] {N D k : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) (v : V N) :
    markedPmSumList W R ι k [v] = 0 := by
  rfl

/-- Recursive equation for a positive number of marked edges. -/
theorem markedPmSumList_cons_cons_succ {α : Type} [Semiring α]
    {N D k : Nat} (W R : WeightsN N D α) (ι : V N → Fin D)
    (v u : V N) (us : List (V N)) :
    markedPmSumList W R ι (k + 1) (v :: u :: us) =
      ((u :: us).map (fun x =>
        W (mkEdge v x (ι v) (ι x)) *
            markedPmSumListAux W R ι (k + 1) us.length
              ((u :: us).erase x) +
          R (mkEdge v x (ι v) (ι x)) *
            markedPmSumListAux W R ι k us.length
              ((u :: us).erase x))).sum := by
  rfl

/-- Fuel-free recurrence for the exactly-one-marked-edge term. -/
theorem markedPmSumList_one_cons {α : Type} [Semiring α]
    {N D : Nat} (W R : WeightsN N D α) (ι : V N → Fin D)
    (v : V N) (vs : List (V N)) :
    markedPmSumList W R ι 1 (v :: vs) =
      (vs.map (fun x =>
        W (mkEdge v x (ι v) (ι x)) *
            markedPmSumList W R ι 1 (vs.erase x) +
          R (mkEdge v x (ι v) (ι x)) *
            pmSumList W ι (vs.erase x))).sum := by
  cases vs with
  | nil => rfl
  | cons u us =>
      simp only [markedPmSumList, pmSumList, List.length_cons,
        markedPmSumListAux]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have hLength : ((u :: us).erase x).length = us.length := by
        have hErase := List.length_erase_add_one hx
        simp only [List.length_cons] at hErase
        omega
      rw [hLength, markedPmSumListAux_zero]

/-- Fuel-free recurrence for any positive marked-edge count. -/
theorem markedPmSumList_succ_cons {α : Type} [Semiring α]
    {N D k : Nat} (W R : WeightsN N D α) (ι : V N → Fin D)
    (v : V N) (vs : List (V N)) :
    markedPmSumList W R ι (k + 1) (v :: vs) =
      (vs.map (fun x =>
        W (mkEdge v x (ι v) (ι x)) *
            markedPmSumList W R ι (k + 1) (vs.erase x) +
          R (mkEdge v x (ι v) (ι x)) *
            markedPmSumList W R ι k (vs.erase x))).sum := by
  cases vs with
  | nil => rfl
  | cons u us =>
      simp only [markedPmSumList, List.length_cons,
        markedPmSumListAux]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have hLength : ((u :: us).erase x).length = us.length := by
        have hErase := List.length_erase_add_one hx
        simp only [List.length_cons] at hErase
        omega
      rw [hLength]

/-- More marked edges than available fuel always gives zero.  The bound is
deliberately coarse (`k > n`, rather than `2*k > n`); it is sufficient for
the finite expansion and keeps the induction elementary. -/
theorem markedPmSumListAux_eq_zero_of_fuel_lt_marked
    {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) :
    ∀ n k L, n < k → markedPmSumListAux W R ι k n L = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro k L hnk
      cases n with
      | zero =>
          simp [markedPmSumListAux, Nat.ne_of_gt hnk]
      | succ n =>
          cases n with
          | zero =>
              simp [markedPmSumListAux]
          | succ n =>
              cases L with
              | nil =>
                  have hk : k ≠ 0 := by omega
                  simp [markedPmSumListAux, hk]
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      cases k with
                      | zero => omega
                      | succ k =>
                          simp only [markedPmSumListAux]
                          apply List.sum_eq_zero
                          intro term hTerm
                          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
                          have hW :
                              markedPmSumListAux W R ι (k + 1) n
                                ((u :: us).erase x) = 0 :=
                            ih n (by omega) (k + 1) ((u :: us).erase x) (by omega)
                          have hR :
                              markedPmSumListAux W R ι k n
                                ((u :: us).erase x) = 0 :=
                            ih n (by omega) k ((u :: us).erase x) (by omega)
                          simp [hW, hR]

/-- Sharp fuel bound: `k` marked edges require at least `2*k` units of
matching fuel. -/
theorem markedPmSumListAux_eq_zero_of_fuel_lt_twice_marked
    {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) :
    ∀ n k L, n < 2 * k → markedPmSumListAux W R ι k n L = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro k L hnk
      cases n with
      | zero =>
          have hk : k ≠ 0 := by omega
          simp [markedPmSumListAux, hk]
      | succ n =>
          cases n with
          | zero =>
              simp [markedPmSumListAux]
          | succ n =>
              cases L with
              | nil =>
                  have hk : k ≠ 0 := by omega
                  simp [markedPmSumListAux, hk]
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      cases k with
                      | zero => omega
                      | succ k =>
                          simp only [markedPmSumListAux]
                          apply List.sum_eq_zero
                          intro term hTerm
                          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
                          have hW :
                              markedPmSumListAux W R ι (k + 1) n
                                ((u :: us).erase x) = 0 :=
                            ih n (by omega) (k + 1) ((u :: us).erase x) (by omega)
                          have hR :
                              markedPmSumListAux W R ι k n
                                ((u :: us).erase x) = 0 :=
                            ih n (by omega) k ((u :: us).erase x) (by omega)
                          simp [hW, hR]

/-- Commute a list sum with a sum over a finite set. -/
theorem list_map_finset_sum_comm
    {α β γ : Type} [AddCommMonoid α]
    (s : Finset β) (F : γ → β → α) (L : List γ) :
    (L.map (fun x => ∑ k ∈ s, F x k)).sum =
      ∑ k ∈ s, (L.map (fun x => F x k)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Algebraic index shift used at one recursive matching step. -/
theorem sum_marked_step {α : Type} [Semiring α]
    (A B : α) (K : Nat → α) (n : Nat)
    (hNext : K (n + 1) = 0) (hNextNext : K (n + 2) = 0) :
    (∑ k ∈ Finset.range (n + 3),
      match k with
      | 0 => A * K 0
      | j + 1 => A * K (j + 1) + B * K j) =
      (A + B) * ∑ k ∈ Finset.range (n + 1), K k := by
  have hShift :
      (∑ k ∈ Finset.range (n + 1), K (k + 1)) + K 0 =
        ∑ k ∈ Finset.range (n + 1), K k := by
    calc
      (∑ k ∈ Finset.range (n + 1), K (k + 1)) + K 0 =
          ∑ k ∈ Finset.range (n + 2), K k := by
            symm
            exact Finset.sum_range_succ' K (n + 1)
      _ = (∑ k ∈ Finset.range (n + 1), K k) + K (n + 1) := by
            exact Finset.sum_range_succ K (n + 1)
      _ = ∑ k ∈ Finset.range (n + 1), K k := by
            rw [hNext, add_zero]
  rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ]
  simp only
  rw [hNext, hNextNext]
  simp only [mul_zero, add_zero]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  calc
    (A * ∑ k ∈ Finset.range (n + 1), K (k + 1) +
          B * ∑ k ∈ Finset.range (n + 1), K k) +
        A * K 0 =
        A * ((∑ k ∈ Finset.range (n + 1), K (k + 1)) + K 0) +
          B * ∑ k ∈ Finset.range (n + 1), K k := by
            noncomm_ring
    _ = A * (∑ k ∈ Finset.range (n + 1), K k) +
          B * ∑ k ∈ Finset.range (n + 1), K k := by rw [hShift]
    _ = (A + B) * ∑ k ∈ Finset.range (n + 1), K k := by
          rw [add_mul]

/-- Binomial expansion of a recursive perfect-matching sum, grouped by the
exact number of edges selected from `R`. -/
theorem pmSumListAux_addWeights_eq_sum_marked
    {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D) :
    ∀ n L,
      pmSumListAux (fun e => W e + R e) ι n L =
        ∑ k ∈ Finset.range (n + 1),
          markedPmSumListAux W R ι k n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro L
      cases n with
      | zero =>
          simp [pmSumListAux, markedPmSumListAux]
      | succ n =>
          cases n with
          | zero =>
              simp [pmSumListAux, markedPmSumListAux]
          | succ n =>
              cases L with
              | nil =>
                  simp [pmSumListAux, markedPmSumListAux]
              | cons v vs =>
                  cases vs with
                  | nil =>
                      simp [pmSumListAux, markedPmSumListAux]
                  | cons u us =>
                      let tail : List (V N) := u :: us
                      let K : V N → Nat → α := fun x k =>
                        markedPmSumListAux W R ι k n (tail.erase x)
                      have hStep :
                          ∀ x ∈ tail,
                            (∑ k ∈ Finset.range (n + 3),
                              match k with
                              | 0 =>
                                  W (mkEdge v x (ι v) (ι x)) * K x 0
                              | j + 1 =>
                                  W (mkEdge v x (ι v) (ι x)) * K x (j + 1) +
                                    R (mkEdge v x (ι v) (ι x)) * K x j) =
                              (W (mkEdge v x (ι v) (ι x)) +
                                  R (mkEdge v x (ι v) (ι x))) *
                                pmSumListAux (fun e => W e + R e) ι n
                                  (tail.erase x) := by
                        intro x hx
                        have hNext : K x (n + 1) = 0 := by
                          exact
                            markedPmSumListAux_eq_zero_of_fuel_lt_twice_marked
                              W R ι n (n + 1) (tail.erase x) (by omega)
                        have hNextNext : K x (n + 2) = 0 := by
                          exact
                            markedPmSumListAux_eq_zero_of_fuel_lt_twice_marked
                              W R ι n (n + 2) (tail.erase x) (by omega)
                        have hIndex :=
                          sum_marked_step
                            (W (mkEdge v x (ι v) (ι x)))
                            (R (mkEdge v x (ι v) (ι x)))
                            (K x) n hNext hNextNext
                        have hIH :=
                          ih n (by omega) (tail.erase x)
                        rw [← hIH] at hIndex
                        exact hIndex
                      simp only [pmSumListAux]
                      change
                        (tail.map (fun x =>
                          (W (mkEdge v x (ι v) (ι x)) +
                              R (mkEdge v x (ι v) (ι x))) *
                            pmSumListAux (fun e => W e + R e) ι n
                              (tail.erase x))).sum =
                          ∑ k ∈ Finset.range (n + 3),
                            markedPmSumListAux W R ι k (n + 2) (v :: tail)
                      calc
                        _ = (tail.map (fun x =>
                              ∑ k ∈ Finset.range (n + 3),
                                match k with
                                | 0 =>
                                    W (mkEdge v x (ι v) (ι x)) * K x 0
                                | j + 1 =>
                                    W (mkEdge v x (ι v) (ι x)) * K x (j + 1) +
                                      R (mkEdge v x (ι v) (ι x)) * K x j)).sum := by
                              apply congrArg List.sum
                              apply List.map_congr_left
                              intro x hx
                              exact (hStep x hx).symm
                        _ = ∑ k ∈ Finset.range (n + 3),
                              (tail.map (fun x =>
                                match k with
                                | 0 =>
                                    W (mkEdge v x (ι v) (ι x)) * K x 0
                                | j + 1 =>
                                    W (mkEdge v x (ι v) (ι x)) * K x (j + 1) +
                                      R (mkEdge v x (ι v) (ι x)) * K x j)).sum :=
                              list_map_finset_sum_comm
                                (Finset.range (n + 3))
                                (fun x k =>
                                  match k with
                                  | 0 =>
                                      W (mkEdge v x (ι v) (ι x)) * K x 0
                                  | j + 1 =>
                                      W (mkEdge v x (ι v) (ι x)) * K x (j + 1) +
                                        R (mkEdge v x (ι v) (ι x)) * K x j)
                                tail
                        _ = ∑ k ∈ Finset.range (n + 3),
                              markedPmSumListAux W R ι k (n + 2)
                                (v :: tail) := by
                              apply Finset.sum_congr rfl
                              intro k hk
                              cases k <;> rfl

/-- Fuel-free form of the marked-edge expansion. -/
theorem pmSumList_addWeights_eq_sum_marked
    {α : Type} [Semiring α] {N D : Nat}
    (W R : WeightsN N D α) (ι : V N → Fin D)
    (L : List (V N)) :
    pmSumList (fun e => W e + R e) ι L =
      ∑ k ∈ Finset.range (L.length + 1),
        markedPmSumList W R ι k L := by
  unfold pmSumList markedPmSumList
  exact pmSumListAux_addWeights_eq_sum_marked W R ι L.length L

/-- Pointwise addition distributes through a list sum. -/
theorem list_sum_map_add_distrib
    {α β : Type} [AddCommMonoid α]
    (F G : β → α) (L : List β) :
    (L.map (fun x => F x + G x)).sum =
      (L.map F).sum + (L.map G).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

/-- Transpose the sum over ordered pairs of distinct elements of a nodup
list.  This is the combinatorial exchange used to group the first two marked
edges. -/
theorem list_sum_erase_transpose
    {α β : Type} [AddCommMonoid α] [DecidableEq β]
    (F : β → β → α) :
    ∀ L : List β, L.Nodup →
      (L.map (fun x => ((L.erase x).map (fun y => F x y)).sum)).sum =
        (L.map (fun y => ((L.erase y).map (fun x => F x y)).sum)).sum := by
  intro L hL
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha : a ∉ L := (List.nodup_cons.mp hL).1
      have hTail : L.Nodup := (List.nodup_cons.mp hL).2
      have hErase :
          ∀ x ∈ L, (a :: L).erase x = a :: L.erase x := by
        intro x hx
        apply List.erase_cons_tail
        intro hbeq
        have hax : a = x := by
          simpa only [beq_iff_eq] using hbeq
        subst x
        exact ha hx
      have hLeft :
          (L.map (fun x =>
            (((a :: L).erase x).map (fun y => F x y)).sum)).sum =
            (L.map (fun x =>
              F x a + ((L.erase x).map (fun y => F x y)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        rw [hErase x hx]
        rfl
      have hRight :
          (L.map (fun y =>
            (((a :: L).erase y).map (fun x => F x y)).sum)).sum =
            (L.map (fun y =>
              F a y + ((L.erase y).map (fun x => F x y)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro y hy
        rw [hErase y hy]
        rfl
      simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
      rw [hLeft, hRight]
      rw [list_sum_map_add_distrib, list_sum_map_add_distrib]
      rw [ih hTail]
      abel

end QuantumLean


/-! ## Inlined module: QuantumLean.NearMatching -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Near-perfect matching sums

`nearPmSumList W ι P L` sums matchings which leave exactly one vertex
unmatched, weighting that vertex by `P`.  The explicit-unmatched-vertex
formula is the bridge between recursive matching bookkeeping and the local
three-vertex rank-two identity.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Left multiplication distributes through a list sum. -/
theorem mul_list_sum {α : Type} [Semiring α]
    (a : α) (L : List α) :
    a * L.sum = (L.map (fun x => a * x)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons, List.map_cons, mul_add, ih]

/-- Fuelled near-perfect matching sum with one unmatched vertex weighted by
`P`. -/
def nearPmSumListAux {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (P : V N → α) :
    Nat → List (V N) → α
  | 0, _ => 0
  | 1, [] => 0
  | 1, v :: _ => P v
  | _ + 2, [] => 0
  | n + 2, v :: vs =>
      P v * pmSumListAux W ι (n + 1) vs +
        (vs.map (fun x =>
          W (mkEdge v x (ι v) (ι x)) *
            nearPmSumListAux W ι P n (vs.erase x))).sum

/-- Fuel-free near-perfect matching sum. -/
def nearPmSumList {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D)
    (P : V N → α) (L : List (V N)) : α :=
  nearPmSumListAux W ι P L.length L

@[simp]
theorem nearPmSumList_nil {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (P : V N → α) :
    nearPmSumList W ι P [] = 0 := by
  rfl

@[simp]
theorem nearPmSumList_singleton {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D)
    (P : V N → α) (v : V N) :
    nearPmSumList W ι P [v] = P v := by
  rfl

/-- Fuel-free head recursion for a near-perfect matching sum. -/
theorem nearPmSumList_cons {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D)
    (P : V N → α) (v : V N) (vs : List (V N)) :
    nearPmSumList W ι P (v :: vs) =
      P v * pmSumList W ι vs +
        (vs.map (fun x =>
          W (mkEdge v x (ι v) (ι x)) *
            nearPmSumList W ι P (vs.erase x))).sum := by
  cases vs with
  | nil => simp [nearPmSumList, pmSumList, nearPmSumListAux, pmSumListAux]
  | cons u us =>
      simp only [nearPmSumList, pmSumList, List.length_cons,
        nearPmSumListAux]
      apply congrArg (fun z => P v * pmSumListAux W ι (us.length + 1)
        (u :: us) + z)
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have hLength : ((u :: us).erase x).length = us.length := by
        have hErase := List.length_erase_add_one hx
        simp only [List.length_cons] at hErase
        omega
      rw [hLength]

/-- A near-perfect matching can equivalently be obtained by choosing its
unmatched vertex first and taking a perfect matching on the complement. -/
theorem nearPmSumList_eq_sum_erase
    {α : Type} [CommSemiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D)
    (P : V N → α) :
    ∀ L : List (V N), L.Nodup →
      nearPmSumList W ι P L =
        (L.map (fun x =>
          P x * pmSumList W ι (L.erase x))).sum := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hL
      cases L with
      | nil => simp
      | cons v vs =>
          have hTail : vs.Nodup := hL.tail
          have hv : v ∉ vs := (List.nodup_cons.mp hL).1
          rw [nearPmSumList_cons]
          simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
          apply congrArg (fun z => P v * pmSumList W ι vs + z)
          have hErase :
              ∀ x ∈ vs, (v :: vs).erase x = v :: vs.erase x := by
            intro x hx
            apply List.erase_cons_tail
            intro hbeq
            have hvx : v = x := by
              simpa only [beq_iff_eq] using hbeq
            subst x
            exact hv hx
          have hExpand :
              ∀ x ∈ vs,
                P x * pmSumList W ι ((v :: vs).erase x) =
                  ((vs.erase x).map (fun y =>
                    W (mkEdge v y (ι v) (ι y)) *
                      (P x * pmSumList W ι ((vs.erase x).erase y)))).sum := by
            intro x hx
            rw [hErase x hx, pmSumList_cons]
            rw [mul_list_sum]
            apply congrArg List.sum
            simp only [List.map_map, Function.comp_def]
            apply List.map_congr_left
            intro y hy
            ac_rfl
          calc
            ((vs.map (fun x =>
                W (mkEdge v x (ι v) (ι x)) *
                  nearPmSumList W ι P (vs.erase x))).sum) =
                (vs.map (fun x =>
                  W (mkEdge v x (ι v) (ι x)) *
                    ((vs.erase x).map (fun y =>
                      P y * pmSumList W ι ((vs.erase x).erase y))).sum)).sum := by
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro x hx
                  have hRestLength : (vs.erase x).length < n := by
                    have hEraseLength := List.length_erase_add_one hx
                    simp only [List.length_cons] at hn
                    omega
                  have hRestNodup : (vs.erase x).Nodup := hTail.erase x
                  rw [ih (vs.erase x).length hRestLength
                    (vs.erase x) rfl hRestNodup]
            _ = (vs.map (fun x =>
                  ((vs.erase x).map (fun y =>
                    W (mkEdge v x (ι v) (ι x)) *
                      (P y * pmSumList W ι ((vs.erase x).erase y)))).sum)).sum := by
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro x hx
                  rw [mul_list_sum]
                  apply congrArg List.sum
                  simp only [List.map_map, Function.comp_def]
            _ = (vs.map (fun y =>
                  ((vs.erase y).map (fun x =>
                    W (mkEdge v x (ι v) (ι x)) *
                      (P y * pmSumList W ι ((vs.erase x).erase y)))).sum)).sum := by
                  exact list_sum_erase_transpose
                    (fun x y =>
                      W (mkEdge v x (ι v) (ι x)) *
                        (P y * pmSumList W ι ((vs.erase x).erase y)))
                    vs hTail
            _ = (vs.map (fun x =>
                  P x * pmSumList W ι ((v :: vs).erase x))).sum := by
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro x hx
                  rw [hExpand x hx]
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro y hy
                  rw [List.erase_comm]

/-- Three-vertex rank-two insertion identity in characteristic two. -/
theorem rankTwo_insert_left {α : Type} (P Q : α → ZMod 2) (a b c : α) :
    rankTwo P Q a b * P c + rankTwo P Q a c * P b =
      P a * rankTwo P Q b c := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp only [rankTwo]
  ring_nf
  simp [h2]

/-- Inserting a new `P`-labelled vertex converts an exactly-one-rank-two-edge
matching sum into a near-perfect matching sum. -/
theorem rankTwo_insertion_identity
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2) (v : V N) :
    ∀ L : List (V N), L.Nodup → v ∉ L → Even L.length →
      P v *
          markedPmSumList W
            (rankTwoVertexWeights (D := D) P Q) ι 1 L =
        (L.map (fun u =>
          rankTwo P Q v u *
            nearPmSumList W ι P (L.erase u))).sum := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hL hv hEven
      cases L with
      | nil => simp [markedPmSumList, markedPmSumListAux]
      | cons a S =>
          have hTail : S.Nodup := hL.tail
          have ha : a ∉ S := (List.nodup_cons.mp hL).1
          have hva : v ≠ a := by
            intro hva
            subst a
            exact hv (by simp)
          have hvTail : v ∉ S := by
            intro hvs
            exact hv (by simp [hvs])
          have hErase :
              ∀ x ∈ S, (a :: S).erase x = a :: S.erase x := by
            intro x hx
            apply List.erase_cons_tail
            intro hbeq
            have hax : a = x := by
              simpa only [beq_iff_eq] using hbeq
            subst x
            exact ha hx
          have hRestLength :
              ∀ x ∈ S, (S.erase x).length + 1 = S.length := by
            intro x hx
            exact List.length_erase_add_one hx
          have hRestEven :
              ∀ x ∈ S, Even (S.erase x).length := by
            intro x hx
            obtain ⟨k, hk⟩ := hEven
            have hlen := hRestLength x hx
            simp only [List.length_cons] at hn
            cases k with
            | zero => omega
            | succ k =>
                refine ⟨k, ?_⟩
                omega
          have hIH :
              ∀ x ∈ S,
                P v *
                    markedPmSumList W
                      (rankTwoVertexWeights (D := D) P Q) ι 1
                        (S.erase x) =
                  ((S.erase x).map (fun u =>
                    rankTwo P Q v u *
                      nearPmSumList W ι P ((S.erase x).erase u))).sum := by
            intro x hx
            have hlt : (S.erase x).length < n := by
              have hlen := hRestLength x hx
              simp only [List.length_cons] at hn
              omega
            exact ih (S.erase x).length hlt (S.erase x) rfl
              (hTail.erase x)
              (fun hmem => hvTail (List.erase_subset hmem))
              (hRestEven x hx)
          have hNearS :
              nearPmSumList W ι P S =
                (S.map (fun x =>
                  P x * pmSumList W ι (S.erase x))).sum :=
            nearPmSumList_eq_sum_erase W ι P S hTail
          have hLocal :
              rankTwo P Q v a * nearPmSumList W ι P S +
                  (S.map (fun x =>
                    rankTwo P Q v x *
                      (P a * pmSumList W ι (S.erase x)))).sum =
                (S.map (fun x =>
                  P v *
                    (rankTwo P Q a x *
                      pmSumList W ι (S.erase x)))).sum := by
            rw [hNearS, mul_list_sum]
            simp only [List.map_map, Function.comp_def]
            rw [← list_sum_map_add_distrib]
            apply congrArg List.sum
            apply List.map_congr_left
            intro x hx
            calc
              rankTwo P Q v a *
                      (P x * pmSumList W ι (S.erase x)) +
                    rankTwo P Q v x *
                      (P a * pmSumList W ι (S.erase x)) =
                  (rankTwo P Q v a * P x +
                      rankTwo P Q v x * P a) *
                    pmSumList W ι (S.erase x) := by ring
              _ = (P v * rankTwo P Q a x) *
                    pmSumList W ι (S.erase x) := by
                      rw [rankTwo_insert_left]
              _ = P v *
                    (rankTwo P Q a x *
                      pmSumList W ι (S.erase x)) := by ring
          have hDouble :
              (S.map (fun x =>
                rankTwo P Q v x *
                  ((S.erase x).map (fun y =>
                    W (mkEdge a y (ι a) (ι y)) *
                      nearPmSumList W ι P ((S.erase x).erase y))).sum)).sum =
                (S.map (fun y =>
                  P v *
                    (W (mkEdge a y (ι a) (ι y)) *
                      markedPmSumList W
                        (rankTwoVertexWeights (D := D) P Q) ι 1
                          (S.erase y)))).sum := by
            calc
              _ = (S.map (fun x =>
                    ((S.erase x).map (fun y =>
                      rankTwo P Q v x *
                        (W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι P
                            ((S.erase x).erase y)))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
              _ = (S.map (fun y =>
                    ((S.erase y).map (fun x =>
                      rankTwo P Q v x *
                        (W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι P
                            ((S.erase x).erase y)))).sum)).sum :=
                    list_sum_erase_transpose
                      (fun x y =>
                        rankTwo P Q v x *
                          (W (mkEdge a y (ι a) (ι y)) *
                            nearPmSumList W ι P
                              ((S.erase x).erase y)))
                      S hTail
              _ = (S.map (fun y =>
                    W (mkEdge a y (ι a) (ι y)) *
                      ((S.erase y).map (fun x =>
                        rankTwo P Q v x *
                          nearPmSumList W ι P
                            ((S.erase y).erase x))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
                    apply List.map_congr_left
                    intro x hx
                    rw [List.erase_comm]
                    ac_rfl
              _ = (S.map (fun y =>
                    W (mkEdge a y (ι a) (ι y)) *
                      (P v *
                        markedPmSumList W
                          (rankTwoVertexWeights (D := D) P Q) ι 1
                            (S.erase y)))).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [← hIH y hy]
              _ = _ := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    ring
          rw [markedPmSumList_one_cons]
          simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
          have hExpandedTail :
              (S.map (fun x =>
                rankTwo P Q v x *
                  nearPmSumList W ι P ((a :: S).erase x))).sum =
                (S.map (fun x =>
                  rankTwo P Q v x *
                    (P a * pmSumList W ι (S.erase x) +
                      ((S.erase x).map (fun y =>
                        W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι P
                            ((S.erase x).erase y))).sum))).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro x hx
            rw [hErase x hx, nearPmSumList_cons]
          have hTailSplit :
              (S.map (fun x =>
                rankTwo P Q v x *
                  (P a * pmSumList W ι (S.erase x) +
                    ((S.erase x).map (fun y =>
                      W (mkEdge a y (ι a) (ι y)) *
                        nearPmSumList W ι P
                          ((S.erase x).erase y))).sum))).sum =
                (S.map (fun x =>
                  rankTwo P Q v x *
                    (P a * pmSumList W ι (S.erase x)))).sum +
                  (S.map (fun x =>
                    rankTwo P Q v x *
                      ((S.erase x).map (fun y =>
                        W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι P
                            ((S.erase x).erase y))).sum)).sum := by
            calc
              _ = (S.map (fun x =>
                    rankTwo P Q v x *
                        (P a * pmSumList W ι (S.erase x)) +
                      rankTwo P Q v x *
                        ((S.erase x).map (fun y =>
                          W (mkEdge a y (ι a) (ι y)) *
                            nearPmSumList W ι P
                              ((S.erase x).erase y))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [mul_add]
              _ = _ := by
                    rw [← list_sum_map_add_distrib]
          rw [hExpandedTail]
          rw [hTailSplit]
          rw [list_sum_map_add_distrib]
          rw [mul_add, mul_list_sum, mul_list_sum]
          simp only [List.map_map, Function.comp_def]
          rw [hDouble]
          simp only [rankTwoVertexWeights, mkEdge]
          rw [← hLocal]
          ring

/-- With one unmatched vertex weighted by `P`, an exactly-one-rank-two-edge
matching sum vanishes on every odd nodup list. -/
theorem rankTwo_open_marked_one_zero
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2) :
    ∀ L : List (V N), L.Nodup → Odd L.length →
      (L.map (fun x =>
        P x *
          markedPmSumList W
            (rankTwoVertexWeights (D := D) P Q) ι 1
              (L.erase x))).sum = 0 := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hL hOdd
      cases L with
      | nil => simp
      | cons a S =>
          have hTail : S.Nodup := hL.tail
          have ha : a ∉ S := (List.nodup_cons.mp hL).1
          have hErase :
              ∀ x ∈ S, (a :: S).erase x = a :: S.erase x := by
            intro x hx
            apply List.erase_cons_tail
            intro hbeq
            have hax : a = x := by
              simpa only [beq_iff_eq] using hbeq
            subst x
            exact ha hx
          obtain ⟨k, hk⟩ := hOdd
          simp only [List.length_cons] at hn hk
          have hTailEven : Even S.length := by
            refine ⟨k, ?_⟩
            omega
          have hRestLength :
              ∀ x ∈ S, (S.erase x).length + 1 = S.length := by
            intro x hx
            exact List.length_erase_add_one hx
          have hRestOdd :
              ∀ x ∈ S, Odd (S.erase x).length := by
            intro x hx
            have hlen := hRestLength x hx
            cases k with
            | zero =>
                have hpos : 0 < S.length := List.length_pos_of_mem hx
                omega
            | succ k =>
                refine ⟨k, ?_⟩
                omega
          have hIH :
              ∀ x ∈ S,
                ((S.erase x).map (fun y =>
                  P y *
                    markedPmSumList W
                      (rankTwoVertexWeights (D := D) P Q) ι 1
                        ((S.erase x).erase y))).sum = 0 := by
            intro x hx
            have hlt : (S.erase x).length < n := by
              have hlen := hRestLength x hx
              omega
            exact ih (S.erase x).length hlt (S.erase x) rfl
              (hTail.erase x) (hRestOdd x hx)
          have hExpandTail :
              (S.map (fun x =>
                P x *
                  markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 1
                      ((a :: S).erase x))).sum =
                (S.map (fun x =>
                  ((S.erase x).map (fun y =>
                    P x *
                      (W (mkEdge a y (ι a) (ι y)) *
                        markedPmSumList W
                          (rankTwoVertexWeights (D := D) P Q) ι 1
                            ((S.erase x).erase y)))).sum)).sum +
                  (S.map (fun x =>
                    ((S.erase x).map (fun y =>
                      P x *
                        (rankTwo P Q a y *
                          pmSumList W ι
                            ((S.erase x).erase y)))).sum)).sum := by
            calc
              _ = (S.map (fun x =>
                    P x *
                      markedPmSumList W
                        (rankTwoVertexWeights (D := D) P Q) ι 1
                          (a :: S.erase x))).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [hErase x hx]
              _ = (S.map (fun x =>
                    P x *
                      (((S.erase x).map (fun y =>
                        W (mkEdge a y (ι a) (ι y)) *
                            markedPmSumList W
                              (rankTwoVertexWeights (D := D) P Q) ι 1
                                ((S.erase x).erase y) +
                          rankTwo P Q a y *
                            pmSumList W ι
                              ((S.erase x).erase y))).sum))).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [markedPmSumList_one_cons]
                    rfl
              _ = (S.map (fun x =>
                    ((S.erase x).map (fun y =>
                      P x *
                        (W (mkEdge a y (ι a) (ι y)) *
                          markedPmSumList W
                            (rankTwoVertexWeights (D := D) P Q) ι 1
                              ((S.erase x).erase y)) +
                      P x *
                        (rankTwo P Q a y *
                          pmSumList W ι
                            ((S.erase x).erase y)))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
                    apply List.map_congr_left
                    intro y hy
                    rw [mul_add]
              _ = _ := by
                    rw [← list_sum_map_add_distrib]
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    exact list_sum_map_add_distrib _ _ (S.erase x)
          have hWZero :
              (S.map (fun x =>
                ((S.erase x).map (fun y =>
                  P x *
                    (W (mkEdge a y (ι a) (ι y)) *
                      markedPmSumList W
                        (rankTwoVertexWeights (D := D) P Q) ι 1
                          ((S.erase x).erase y)))).sum)).sum = 0 := by
            calc
              _ = (S.map (fun y =>
                    ((S.erase y).map (fun x =>
                      P x *
                        (W (mkEdge a y (ι a) (ι y)) *
                          markedPmSumList W
                            (rankTwoVertexWeights (D := D) P Q) ι 1
                              ((S.erase x).erase y)))).sum)).sum :=
                    list_sum_erase_transpose
                      (fun x y =>
                        P x *
                          (W (mkEdge a y (ι a) (ι y)) *
                            markedPmSumList W
                              (rankTwoVertexWeights (D := D) P Q) ι 1
                                ((S.erase x).erase y)))
                      S hTail
              _ = (S.map (fun y =>
                    W (mkEdge a y (ι a) (ι y)) *
                      ((S.erase y).map (fun x =>
                        P x *
                          markedPmSumList W
                            (rankTwoVertexWeights (D := D) P Q) ι 1
                              ((S.erase y).erase x))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
                    apply List.map_congr_left
                    intro x hx
                    rw [List.erase_comm]
                    ac_rfl
              _ = 0 := by
                    apply List.sum_eq_zero
                    intro term hTerm
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hTerm
                    rw [hIH y hy, mul_zero]
          have hRInsert :
              (S.map (fun x =>
                ((S.erase x).map (fun y =>
                  P x *
                    (rankTwo P Q a y *
                      pmSumList W ι
                        ((S.erase x).erase y)))).sum)).sum =
                P a *
                  markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 1 S := by
            calc
              _ = (S.map (fun y =>
                    ((S.erase y).map (fun x =>
                      P x *
                        (rankTwo P Q a y *
                          pmSumList W ι
                            ((S.erase x).erase y)))).sum)).sum :=
                    list_sum_erase_transpose
                      (fun x y =>
                        P x *
                          (rankTwo P Q a y *
                            pmSumList W ι
                              ((S.erase x).erase y)))
                      S hTail
              _ = (S.map (fun y =>
                    rankTwo P Q a y *
                      ((S.erase y).map (fun x =>
                        P x *
                          pmSumList W ι
                            ((S.erase y).erase x))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
                    apply List.map_congr_left
                    intro x hx
                    rw [List.erase_comm]
                    ac_rfl
              _ = (S.map (fun y =>
                    rankTwo P Q a y *
                      nearPmSumList W ι P (S.erase y))).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [nearPmSumList_eq_sum_erase W ι P
                      (S.erase y) (hTail.erase y)]
              _ = _ := (rankTwo_insertion_identity
                    W ι P Q a S hTail ha hTailEven).symm
          simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
          rw [hExpandTail, hWZero, zero_add, hRInsert]
          have h2 : (2 : ZMod 2) = 0 := by decide
          ring_nf
          simp [h2]

/-- The exactly-two-rank-two-edge part of a matching expansion vanishes in
characteristic two. -/
theorem markedPmSumList_rankTwo_two_zero
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2) :
    ∀ L : List (V N), L.Nodup → Even L.length →
      markedPmSumList W
        (rankTwoVertexWeights (D := D) P Q) ι 2 L = 0 := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hL hEven
      cases L with
      | nil => rfl
      | cons v S =>
          have hTail : S.Nodup := hL.tail
          obtain ⟨k, hk⟩ := hEven
          simp only [List.length_cons] at hn hk
          have hSOdd : Odd S.length := by
            cases k with
            | zero => omega
            | succ k =>
                refine ⟨k, ?_⟩
                omega
          have hRestLength :
              ∀ x ∈ S, (S.erase x).length + 1 = S.length := by
            intro x hx
            exact List.length_erase_add_one hx
          have hRestEven :
              ∀ x ∈ S, Even (S.erase x).length := by
            intro x hx
            obtain ⟨j, hj⟩ := hSOdd
            have hlen := hRestLength x hx
            refine ⟨j, ?_⟩
            omega
          have hMarkedTwo :
              ∀ x ∈ S,
                markedPmSumList W
                  (rankTwoVertexWeights (D := D) P Q) ι 2
                    (S.erase x) = 0 := by
            intro x hx
            have hlt : (S.erase x).length < n := by
              have hlen := hRestLength x hx
              omega
            exact ih (S.erase x).length hlt (S.erase x) rfl
              (hTail.erase x) (hRestEven x hx)
          have hOpenP :
              (S.map (fun x =>
                P x *
                  markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 1
                      (S.erase x))).sum = 0 :=
            rankTwo_open_marked_one_zero W ι P Q S hTail hSOdd
          have hRankComm :
              rankTwoVertexWeights (D := D) Q P =
                rankTwoVertexWeights (D := D) P Q := by
            funext e
            simp only [rankTwoVertexWeights, rankTwo]
            ring
          have hOpenQ :
              (S.map (fun x =>
                Q x *
                  markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 1
                      (S.erase x))).sum = 0 := by
            have hQ :=
              rankTwo_open_marked_one_zero W ι Q P S hTail hSOdd
            rw [hRankComm] at hQ
            exact hQ
          have hFirstZero :
              (S.map (fun x =>
                W (mkEdge v x (ι v) (ι x)) *
                  markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 2
                      (S.erase x))).sum = 0 := by
            apply List.sum_eq_zero
            intro term hTerm
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
            rw [hMarkedTwo x hx, mul_zero]
          have hSecondZero :
              (S.map (fun x =>
                rankTwo P Q v x *
                  markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 1
                      (S.erase x))).sum = 0 := by
            calc
              _ = (S.map (fun x =>
                    P v *
                        (Q x *
                          markedPmSumList W
                            (rankTwoVertexWeights (D := D) P Q) ι 1
                              (S.erase x)) +
                      Q v *
                        (P x *
                          markedPmSumList W
                            (rankTwoVertexWeights (D := D) P Q) ι 1
                              (S.erase x)))).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    simp only [rankTwo]
                    ring
              _ = (S.map (fun x =>
                    P v *
                      (Q x *
                        markedPmSumList W
                          (rankTwoVertexWeights (D := D) P Q) ι 1
                            (S.erase x)))).sum +
                  (S.map (fun x =>
                    Q v *
                      (P x *
                        markedPmSumList W
                          (rankTwoVertexWeights (D := D) P Q) ι 1
                            (S.erase x)))).sum :=
                    list_sum_map_add_distrib _ _ S
              _ = P v *
                    (S.map (fun x =>
                      Q x *
                        markedPmSumList W
                          (rankTwoVertexWeights (D := D) P Q) ι 1
                            (S.erase x))).sum +
                  Q v *
                    (S.map (fun x =>
                      P x *
                        markedPmSumList W
                          (rankTwoVertexWeights (D := D) P Q) ι 1
                            (S.erase x))).sum := by
                    rw [mul_list_sum, mul_list_sum]
                    simp only [List.map_map, Function.comp_def]
              _ = 0 := by rw [hOpenQ, hOpenP, mul_zero, mul_zero, add_zero]
          rw [markedPmSumList_succ_cons (k := 1)]
          rw [list_sum_map_add_distrib, hFirstZero]
          simp only [rankTwoVertexWeights, mkEdge]
          rw [hSecondZero, add_zero]

/-- Every term using `j + 2` rank-two edges vanishes.  Once the two-edge
case is known, all higher cases follow directly from the marked-edge
recurrence. -/
theorem markedPmSumList_rankTwo_add_two_zero
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2) :
    ∀ j L, L.Nodup → Even L.length →
      markedPmSumList W
        (rankTwoVertexWeights (D := D) P Q) ι (j + 2) L = 0 := by
  intro j
  induction j with
  | zero =>
      intro L hL hEven
      exact markedPmSumList_rankTwo_two_zero W ι P Q L hL hEven
  | succ j ihJ =>
      intro L hL hEven
      generalize hn : L.length = n
      induction n using Nat.strong_induction_on generalizing L with
      | ind n ih =>
          cases L with
          | nil => rfl
          | cons v S =>
              have hTail : S.Nodup := hL.tail
              obtain ⟨k, hk⟩ := hEven
              simp only [List.length_cons] at hn hk
              have hSOdd : Odd S.length := by
                cases k with
                | zero => omega
                | succ k =>
                    refine ⟨k, ?_⟩
                    omega
              have hRestLength :
                  ∀ x ∈ S, (S.erase x).length + 1 = S.length := by
                intro x hx
                exact List.length_erase_add_one hx
              have hRestEven :
                  ∀ x ∈ S, Even (S.erase x).length := by
                intro x hx
                obtain ⟨t, ht⟩ := hSOdd
                have hlen := hRestLength x hx
                refine ⟨t, ?_⟩
                omega
              have hCurrent :
                  ∀ x ∈ S,
                    markedPmSumList W
                      (rankTwoVertexWeights (D := D) P Q) ι
                        (Nat.succ j + 2) (S.erase x) = 0 := by
                intro x hx
                have hlt : (S.erase x).length < n := by
                  have hlen := hRestLength x hx
                  omega
                exact ih (S.erase x).length hlt (S.erase x)
                  (hTail.erase x) (hRestEven x hx) rfl
              have hPrevious :
                  ∀ x ∈ S,
                    markedPmSumList W
                      (rankTwoVertexWeights (D := D) P Q) ι
                        (j + 2) (S.erase x) = 0 := by
                intro x hx
                exact ihJ (S.erase x) (hTail.erase x) (hRestEven x hx)
              have hCount :
                  Nat.succ j + 2 = (j + 2) + 1 := by omega
              rw [hCount]
              rw [markedPmSumList_succ_cons (k := j + 2)]
              apply List.sum_eq_zero
              intro term hTerm
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
              rw [← hCount, hCurrent x hx, hPrevious x hx]
              simp

/-- `k ≥ 2` form of `markedPmSumList_rankTwo_add_two_zero`. -/
theorem markedPmSumList_rankTwo_ge_two_zero
    {N D k : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2)
    (L : List (V N)) (hL : L.Nodup) (hEven : Even L.length)
    (hk : 2 ≤ k) :
    markedPmSumList W
      (rankTwoVertexWeights (D := D) P Q) ι k L = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_comm] using
    markedPmSumList_rankTwo_add_two_zero W ι P Q j L hL hEven

/-- A finite range sum whose terms from index two onward vanish. -/
theorem sum_range_eq_first_two_of_ge_two_zero
    {α : Type} [AddCommMonoid α] (F : Nat → α) :
    ∀ n, 2 ≤ n → (∀ k, 2 ≤ k → F k = 0) →
      (∑ k ∈ Finset.range (n + 1), F k) = F 0 + F 1 := by
  intro n hn hZero
  induction n, hn using Nat.le_induction with
  | base =>
      simp [Finset.sum_range_succ, hZero 2 (by omega)]
  | succ n hn ih =>
      rw [Finset.sum_range_succ, ih, hZero (n + 1) (by omega), add_zero]

/-- Rank-two update linearization for an arbitrary nodup even vertex list. -/
theorem pmSumList_add_rankTwo_vertex
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2)
    (L : List (V N)) (hL : L.Nodup) (hEven : Even L.length) :
    pmSumList
        (fun e => W e + rankTwoVertexWeights (D := D) P Q e) ι L =
      pmSumList W ι L +
        markedPmSumList W
          (rankTwoVertexWeights (D := D) P Q) ι 1 L := by
  rw [pmSumList_addWeights_eq_sum_marked]
  by_cases hLength : 2 ≤ L.length
  · rw [sum_range_eq_first_two_of_ge_two_zero
      (fun k =>
        markedPmSumList W
          (rankTwoVertexWeights (D := D) P Q) ι k L)
      L.length hLength]
    · rw [markedPmSumList_zero]
    · intro k hk
      exact markedPmSumList_rankTwo_ge_two_zero
        W ι P Q L hL hEven hk
  · obtain ⟨k, hk⟩ := hEven
    have hZero : L.length = 0 := by omega
    have hNil : L = [] := List.eq_nil_of_length_eq_zero hZero
    subst L
    simp [markedPmSumList, markedPmSumListAux, pmSumList, pmSumListAux]

/-- Once a coloring is fixed, the marked matching sums for the color-sensitive
and vertex-specialized rank-two updates agree. -/
theorem markedPmSumListAux_rankTwoColor_eq_vertex
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (P Q : V N → Fin D → ZMod 2) (ι : V N → Fin D) :
    ∀ n k L,
      markedPmSumListAux W (rankTwoColorWeights P Q) ι k n L =
        markedPmSumListAux W
          (rankTwoVertexWeights
            (fun u => P u (ι u)) (fun u => Q u (ι u))) ι k n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro k L
      cases n with
      | zero =>
          simp [markedPmSumListAux]
      | succ n =>
          cases n with
          | zero =>
              rfl
          | succ n =>
              cases L with
              | nil =>
                  simp [markedPmSumListAux]
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      cases k with
                      | zero =>
                          simp only [markedPmSumListAux, ih n (by omega)]
                      | succ k =>
                          simp only [markedPmSumListAux,
                            rankTwoColorWeights, rankTwoVertexWeights,
                            rankTwo, mkEdge, ih n (by omega)]

theorem markedPmSumList_rankTwoColor_eq_vertex
    {N D k : Nat} (W : WeightsN N D (ZMod 2))
    (P Q : V N → Fin D → ZMod 2) (ι : V N → Fin D)
    (L : List (V N)) :
    markedPmSumList W (rankTwoColorWeights P Q) ι k L =
      markedPmSumList W
        (rankTwoVertexWeights
          (fun u => P u (ι u)) (fun u => Q u (ι u))) ι k L := by
  unfold markedPmSumList
  exact markedPmSumListAux_rankTwoColor_eq_vertex
    W P Q ι L.length k L

/-- After fixing a coloring, adding the color-sensitive rank-two update is
definitionally the same at every recursive edge evaluation as adding the
corresponding vertex-specialized update. -/
theorem pmSumListAux_add_rankTwoColor_eq_vertex
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (P Q : V N → Fin D → ZMod 2) (ι : V N → Fin D) :
    ∀ n L,
      pmSumListAux
          (fun e => W e + rankTwoColorWeights P Q e) ι n L =
        pmSumListAux
          (fun e =>
            W e +
              rankTwoVertexWeights
                (fun u => P u (ι u)) (fun u => Q u (ι u)) e) ι n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro L
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              cases L with
              | nil => rfl
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      simp only [pmSumListAux]
                      apply congrArg List.sum
                      apply List.map_congr_left
                      intro x hx
                      rw [ih n (by omega) ((u :: us).erase x)]
                      rfl

/-- Color-sensitive form of the rank-two update linearization. -/
theorem pmSumList_add_rankTwo_color
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → Fin D → ZMod 2)
    (L : List (V N)) (hL : L.Nodup) (hEven : Even L.length) :
    pmSumList
        (fun e => W e + rankTwoColorWeights P Q e) ι L =
      pmSumList W ι L +
        markedPmSumList W (rankTwoColorWeights P Q) ι 1 L := by
  let Pι : V N → ZMod 2 := fun u => P u (ι u)
  let Qι : V N → ZMod 2 := fun u => Q u (ι u)
  have hVertex :=
    pmSumList_add_rankTwo_vertex W ι Pι Qι L hL hEven
  have hAdd :
      pmSumList
          (fun e => W e + rankTwoColorWeights P Q e) ι L =
        pmSumList
          (fun e => W e + rankTwoVertexWeights Pι Qι e) ι L := by
    unfold pmSumList
    simpa [Pι, Qι] using
      pmSumListAux_add_rankTwoColor_eq_vertex
        W P Q ι L.length L
  rw [hAdd, hVertex]
  exact congrArg (fun z => pmSumList W ι L + z)
    (markedPmSumList_rankTwoColor_eq_vertex W P Q ι L).symm

/-- An exactly-one rank-two edge can be opened at its `P` endpoint.  The
remaining odd list is a near-perfect matching whose unmatched vertex carries
the `Q` endpoint.  The two possible orientations of the opened edge produce
the two summands in `rankTwo`. -/
theorem markedPmSumList_rankTwo_eq_sum_near
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (P Q : V N → ZMod 2) :
    ∀ L : List (V N), L.Nodup → Even L.length →
      markedPmSumList W
          (rankTwoVertexWeights (D := D) P Q) ι 1 L =
        (L.map (fun u =>
          P u * nearPmSumList W ι Q (L.erase u))).sum := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hL hEven
      cases L with
      | nil =>
          simp
      | cons a S =>
          have hTail : S.Nodup := hL.tail
          have ha : a ∉ S := (List.nodup_cons.mp hL).1
          have hErase :
              ∀ x ∈ S, (a :: S).erase x = a :: S.erase x := by
            intro x hx
            apply List.erase_cons_tail
            intro hbeq
            have hax : a = x := by
              simpa only [beq_iff_eq] using hbeq
            subst x
            exact ha hx
          have hRestLength :
              ∀ x ∈ S, (S.erase x).length + 1 = S.length := by
            intro x hx
            exact List.length_erase_add_one hx
          have hRestEven :
              ∀ x ∈ S, Even (S.erase x).length := by
            intro x hx
            obtain ⟨k, hk⟩ := hEven
            have hlen := hRestLength x hx
            simp only [List.length_cons] at hn hk
            cases k with
            | zero => omega
            | succ k =>
                refine ⟨k, ?_⟩
                omega
          have hIH :
              ∀ x ∈ S,
                markedPmSumList W
                    (rankTwoVertexWeights (D := D) P Q) ι 1
                      (S.erase x) =
                  ((S.erase x).map (fun u =>
                    P u *
                      nearPmSumList W ι Q
                        ((S.erase x).erase u))).sum := by
            intro x hx
            have hlt : (S.erase x).length < n := by
              have hlen := hRestLength x hx
              simp only [List.length_cons] at hn
              omega
            exact ih (S.erase x).length hlt (S.erase x) rfl
              (hTail.erase x) (hRestEven x hx)
          have hNearS :
              nearPmSumList W ι Q S =
                (S.map (fun x =>
                  Q x * pmSumList W ι (S.erase x))).sum :=
            nearPmSumList_eq_sum_erase W ι Q S hTail
          have hEdge :
              P a * nearPmSumList W ι Q S +
                  (S.map (fun x =>
                    P x * (Q a * pmSumList W ι (S.erase x)))).sum =
                (S.map (fun x =>
                  rankTwo P Q a x *
                    pmSumList W ι (S.erase x))).sum := by
            rw [hNearS, mul_list_sum]
            simp only [List.map_map, Function.comp_def]
            rw [← list_sum_map_add_distrib]
            apply congrArg List.sum
            apply List.map_congr_left
            intro x hx
            simp only [rankTwo]
            ring
          have hDouble :
              (S.map (fun x =>
                P x *
                  ((S.erase x).map (fun y =>
                    W (mkEdge a y (ι a) (ι y)) *
                      nearPmSumList W ι Q
                        ((S.erase x).erase y))).sum)).sum =
                (S.map (fun y =>
                  W (mkEdge a y (ι a) (ι y)) *
                    markedPmSumList W
                      (rankTwoVertexWeights (D := D) P Q) ι 1
                        (S.erase y))).sum := by
            calc
              _ = (S.map (fun x =>
                    ((S.erase x).map (fun y =>
                      P x *
                        (W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι Q
                            ((S.erase x).erase y)))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
              _ = (S.map (fun y =>
                    ((S.erase y).map (fun x =>
                      P x *
                        (W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι Q
                            ((S.erase x).erase y)))).sum)).sum :=
                    list_sum_erase_transpose
                      (fun x y =>
                        P x *
                          (W (mkEdge a y (ι a) (ι y)) *
                            nearPmSumList W ι Q
                              ((S.erase x).erase y)))
                      S hTail
              _ = (S.map (fun y =>
                    W (mkEdge a y (ι a) (ι y)) *
                      ((S.erase y).map (fun x =>
                        P x *
                          nearPmSumList W ι Q
                            ((S.erase y).erase x))).sum)).sum := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [mul_list_sum]
                    apply congrArg List.sum
                    simp only [List.map_map, Function.comp_def]
                    apply List.map_congr_left
                    intro x hx
                    rw [List.erase_comm]
                    ac_rfl
              _ = _ := by
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro y hy
                    rw [← hIH y hy]
          rw [markedPmSumList_one_cons]
          simp only [List.map_cons, List.sum_cons, List.erase_cons_head,
            rankTwoVertexWeights, mkEdge]
          have hExpandedTail :
              (S.map (fun x =>
                P x *
                  nearPmSumList W ι Q ((a :: S).erase x))).sum =
                (S.map (fun x =>
                  P x *
                    (Q a * pmSumList W ι (S.erase x) +
                      ((S.erase x).map (fun y =>
                        W (mkEdge a y (ι a) (ι y)) *
                          nearPmSumList W ι Q
                            ((S.erase x).erase y))).sum))).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro x hx
            rw [hErase x hx, nearPmSumList_cons]
          rw [hExpandedTail]
          calc
            (S.map (fun x =>
                W (mkEdge a x (ι a) (ι x)) *
                    markedPmSumList W
                      (rankTwoVertexWeights (D := D) P Q) ι 1
                        (S.erase x) +
                  rankTwo P Q a x *
                    pmSumList W ι (S.erase x))).sum =
                (S.map (fun x =>
                  rankTwo P Q a x *
                    pmSumList W ι (S.erase x))).sum +
                  (S.map (fun x =>
                    W (mkEdge a x (ι a) (ι x)) *
                      markedPmSumList W
                        (rankTwoVertexWeights (D := D) P Q) ι 1
                          (S.erase x))).sum := by
                    rw [← list_sum_map_add_distrib]
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    ac_rfl
            _ = (P a * nearPmSumList W ι Q S +
                  (S.map (fun x =>
                    P x * (Q a * pmSumList W ι (S.erase x)))).sum) +
                (S.map (fun x =>
                  P x *
                    ((S.erase x).map (fun y =>
                      W (mkEdge a y (ι a) (ι y)) *
                        nearPmSumList W ι Q
                          ((S.erase x).erase y))).sum)).sum := by
                    rw [← hEdge, ← hDouble]
            _ = P a * nearPmSumList W ι Q S +
                ((S.map (fun x =>
                  P x * (Q a * pmSumList W ι (S.erase x)))).sum +
                (S.map (fun x =>
                  P x *
                    ((S.erase x).map (fun y =>
                      W (mkEdge a y (ι a) (ι y)) *
                        nearPmSumList W ι Q
                          ((S.erase x).erase y))).sum)).sum) := by
                    ac_rfl
            _ = _ := by
                    congr 1
                    rw [← list_sum_map_add_distrib]
                    apply congrArg List.sum
                    apply List.map_congr_left
                    intro x hx
                    rw [mul_add]

end QuantumLean


/-! ## Inlined module: QuantumLean.Permutation -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Permutation invariance of symmetric matching sums

Formal Conjectures computes a perfect-matching sum by recursively taking the
head of a list.  This module proves that the result is independent of the
chosen list order when the evaluated edge weight is symmetric.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Turn the canonical-orientation Formal Conjectures weights into an
endpoint-symmetric weight function. -/
def orderedWeights {N D : Nat} (W : WeightsN N D (ZMod 2)) :
    WeightsN N D (ZMod 2) :=
  fun e => orderedWeight W e.u e.v e.i e.j

@[simp]
theorem orderedWeights_apply {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (e : EdgeN N D) :
    orderedWeights W e = orderedWeight W e.u e.v e.i e.j := by
  rfl

/-- Sorting the endpoints makes evaluation symmetric under simultaneously
swapping the two vertices and their colors. -/
theorem orderedWeight_swap {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (u v : V N) (i j : Fin D) :
    orderedWeight W u v i j = orderedWeight W v u j i := by
  by_cases huv : u < v
  · have hvu : ¬v < u := not_lt_of_ge (le_of_lt huv)
    simp [orderedWeight, huv, hvu]
  · by_cases hvu : v < u
    · simp [orderedWeight, huv, hvu]
    · have huvLe : u ≤ v := not_lt.mp hvu
      have hvuLe : v ≤ u := not_lt.mp huv
      have huvEq : u = v := le_antisymm huvLe hvuLe
      subst v
      simp [orderedWeight]

/-- `orderedWeights` satisfies the symmetry hypothesis used by
`pmSumList_perm`. -/
theorem orderedWeights_sym {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (ι : V N → Fin D) (u v : V N) :
    orderedWeights W (mkEdge u v (ι u) (ι v)) =
      orderedWeights W (mkEdge v u (ι v) (ι u)) := by
  exact orderedWeight_swap W u v (ι u) (ι v)

/-- On a strictly increasing list, the symmetric orientation wrapper agrees
with the original Formal Conjectures weight orientation. -/
theorem pmSumList_orderedWeights_eq_of_pairwise_lt
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) :
    ∀ L : List (V N), L.Pairwise (· < ·) →
      pmSumList (orderedWeights W) ι L = pmSumList W ι L := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hPair
      cases L with
      | nil => rfl
      | cons v S =>
          rw [pmSumList_cons, pmSumList_cons]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          have hvx : v < x := (List.pairwise_cons.mp hPair).1 x hx
          change
            orderedWeight W v x (ι v) (ι x) *
                pmSumList (orderedWeights W) ι (S.erase x) =
              W (mkEdge v x (ι v) (ι x)) *
                pmSumList W ι (S.erase x)
          rw [orderedWeight_of_lt W v x (ι v) (ι x) hvx]
          apply congrArg
            (fun z => W (mkEdge v x (ι v) (ι x)) * z)
          have hRestLength : (S.erase x).length < n := by
            have hErase := List.length_erase_add_one hx
            simp only [List.length_cons] at hn
            omega
          exact ih (S.erase x).length hRestLength
            (S.erase x) rfl ((List.pairwise_cons.mp hPair).2.erase x)

/-- Swapping the first two vertices does not change a symmetric matching
sum. -/
theorem pmSumList_swap_head
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D) (a b : V N) (L : List (V N))
    (hFull : (a :: b :: L).Nodup)
    (hSym : ∀ u v,
      W (mkEdge u v (ι u) (ι v)) =
        W (mkEdge v u (ι v) (ι u))) :
    pmSumList W ι (a :: b :: L) =
      pmSumList W ι (b :: a :: L) := by
  have hL : L.Nodup := hFull.tail.tail
  have haL : a ∉ L := by
    intro ha
    exact (List.nodup_cons.mp hFull).1 (by simp [ha])
  have hbL : b ∉ L := (List.nodup_cons.mp hFull.tail).1
  have hEraseB :
      ∀ x ∈ L, (b :: L).erase x = b :: L.erase x := by
    intro x hx
    apply List.erase_cons_tail
    intro hbeq
    have hbx : b = x := by simpa only [beq_iff_eq] using hbeq
    subst x
    exact hbL hx
  have hEraseA :
      ∀ x ∈ L, (a :: L).erase x = a :: L.erase x := by
    intro x hx
    apply List.erase_cons_tail
    intro hbeq
    have hax : a = x := by simpa only [beq_iff_eq] using hbeq
    subst x
    exact haL hx
  have hExpandB :
      ∀ x ∈ L,
        pmSumList W ι (b :: L.erase x) =
          ((L.erase x).map (fun y =>
            W (mkEdge b y (ι b) (ι y)) *
              pmSumList W ι ((L.erase x).erase y))).sum := by
    intro x hx
    exact pmSumList_cons W ι b (L.erase x)
  have hExpandA :
      ∀ y ∈ L,
        pmSumList W ι (a :: L.erase y) =
          ((L.erase y).map (fun x =>
            W (mkEdge a x (ι a) (ι x)) *
              pmSumList W ι ((L.erase y).erase x))).sum := by
    intro y hy
    exact pmSumList_cons W ι a (L.erase y)
  have hDouble :
      (L.map (fun x =>
        W (mkEdge a x (ι a) (ι x)) *
          ((L.erase x).map (fun y =>
            W (mkEdge b y (ι b) (ι y)) *
              pmSumList W ι ((L.erase x).erase y))).sum)).sum =
        (L.map (fun y =>
          W (mkEdge b y (ι b) (ι y)) *
            ((L.erase y).map (fun x =>
              W (mkEdge a x (ι a) (ι x)) *
                pmSumList W ι ((L.erase y).erase x))).sum)).sum := by
    calc
      _ = (L.map (fun x =>
            ((L.erase x).map (fun y =>
              W (mkEdge a x (ι a) (ι x)) *
                (W (mkEdge b y (ι b) (ι y)) *
                  pmSumList W ι
                    ((L.erase x).erase y)))).sum)).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro x hx
              rw [mul_list_sum]
              apply congrArg List.sum
              simp only [List.map_map, Function.comp_def]
      _ = (L.map (fun y =>
            ((L.erase y).map (fun x =>
              W (mkEdge a x (ι a) (ι x)) *
                (W (mkEdge b y (ι b) (ι y)) *
                  pmSumList W ι
                    ((L.erase x).erase y)))).sum)).sum :=
              list_sum_erase_transpose
                (fun x y =>
                  W (mkEdge a x (ι a) (ι x)) *
                    (W (mkEdge b y (ι b) (ι y)) *
                      pmSumList W ι ((L.erase x).erase y)))
                L hL
      _ = _ := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro y hy
              rw [mul_list_sum]
              apply congrArg List.sum
              simp only [List.map_map, Function.comp_def]
              apply List.map_congr_left
              intro x hx
              rw [List.erase_comm]
              ac_rfl
  rw [pmSumList_cons, pmSumList_cons]
  simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
  have hTailA :
      (L.map (fun x =>
        W (mkEdge a x (ι a) (ι x)) *
          pmSumList W ι (b :: L.erase x))).sum =
        (L.map (fun x =>
          W (mkEdge a x (ι a) (ι x)) *
            ((L.erase x).map (fun y =>
              W (mkEdge b y (ι b) (ι y)) *
                pmSumList W ι ((L.erase x).erase y))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hExpandB x hx]
  have hTailB :
      (L.map (fun y =>
        W (mkEdge b y (ι b) (ι y)) *
          pmSumList W ι (a :: L.erase y))).sum =
        (L.map (fun y =>
          W (mkEdge b y (ι b) (ι y)) *
            ((L.erase y).map (fun x =>
              W (mkEdge a x (ι a) (ι x)) *
                pmSumList W ι ((L.erase y).erase x))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    rw [hExpandA y hy]
  have hCleanA :
      (L.map (fun x =>
        W (mkEdge a x (ι a) (ι x)) *
          pmSumList W ι ((b :: L).erase x))).sum =
        (L.map (fun x =>
          W (mkEdge a x (ι a) (ι x)) *
            pmSumList W ι (b :: L.erase x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hEraseB x hx]
  have hCleanB :
      (L.map (fun x =>
        W (mkEdge b x (ι b) (ι x)) *
          pmSumList W ι ((a :: L).erase x))).sum =
        (L.map (fun x =>
          W (mkEdge b x (ι b) (ι x)) *
            pmSumList W ι (a :: L.erase x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hEraseA x hx]
  rw [hCleanA, hCleanB, hTailA, hTailB, hDouble, hSym a b]

/-- A symmetric matching sum is invariant under every permutation of a
nodup vertex list. -/
theorem pmSumList_perm
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (ι : V N → Fin D)
    (hSym : ∀ u v,
      W (mkEdge u v (ι u) (ι v)) =
        W (mkEdge v u (ι v) (ι u))) :
    ∀ L K : List (V N), L.Nodup → L.Perm K →
      pmSumList W ι L = pmSumList W ι K := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro K hL hPerm
      induction hPerm with
      | nil => rfl
      | @cons a L K hPerm ihPerm =>
          have hTailL : L.Nodup := hL.tail
          have hTailK : K.Nodup := hPerm.nodup_iff.mp hTailL
          rw [pmSumList_cons, pmSumList_cons]
          let F : V N → ZMod 2 := fun x =>
            W (mkEdge a x (ι a) (ι x)) *
              pmSumList W ι (K.erase x)
          calc
            (L.map (fun x =>
                W (mkEdge a x (ι a) (ι x)) *
                  pmSumList W ι (L.erase x))).sum =
                (L.map F).sum := by
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro x hx
                  apply congrArg
                    (fun z => W (mkEdge a x (ι a) (ι x)) * z)
                  have hErasePerm : (L.erase x).Perm (K.erase x) :=
                    hPerm.erase x
                  have hEraseLength : (L.erase x).length < n := by
                    have hLength := List.length_erase_add_one hx
                    simp only [List.length_cons] at hn
                    omega
                  exact ih (L.erase x).length hEraseLength
                    (L.erase x) rfl (K.erase x)
                    (hTailL.erase x) hErasePerm
            _ = (K.map F).sum := (hPerm.map F).sum_eq
      | @swap a b L =>
          exact pmSumList_swap_head W ι b a L hL hSym
      | @trans L K M h₁ h₂ ih₁ ih₂ =>
          have hnK : K.length = n := h₁.length_eq.symm.trans hn
          exact (ih₁ hn hL).trans
            (ih₂ hnK (h₁.nodup_iff.mp hL))

end QuantumLean


/-! ## Inlined module: QuantumLean.PivotIdentity -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# The pivot-first contraction identity

This module proves the matching identity after the two pivot vertices have
been placed at the front of the recursive vertex list.  No finite search,
certificate checker, `native_decide`, or code generation is involved.
-/

open scoped BigOperators
open MonochromaticQuantumGraph

namespace QuantumLean

/-- Assign colors `a,b` to two distinguished vertices. -/
def setTwoColors {N D : Nat} (ι : V N → Fin D) (p q : V N)
    (a b : Fin D) : V N → Fin D :=
  Function.update (Function.update ι p a) q b

@[simp]
theorem setTwoColors_right {N D : Nat} (ι : V N → Fin D)
    (p q : V N) (a b : Fin D) :
    setTwoColors ι p q a b q = b := by
  simp [setTwoColors]

@[simp]
theorem setTwoColors_left {N D : Nat} (ι : V N → Fin D)
    (p q : V N) (a b : Fin D) (hpq : p ≠ q) :
    setTwoColors ι p q a b p = a := by
  simp [setTwoColors, hpq]

@[simp]
theorem setTwoColors_of_ne {N D : Nat} (ι : V N → Fin D)
    (p q v : V N) (a b : Fin D) (hvp : v ≠ p) (hvq : v ≠ q) :
    setTwoColors ι p q a b v = ι v := by
  simp [setTwoColors, hvp, hvq]

/-- Profile obtained by summing the color at a pivot which is placed to the
left of every residual vertex in the recursive list. -/
def leftPivotProfile {N : Nat} (W : WeightsN N 3 (ZMod 2))
    (p u : V N) (i : Fin 3) : ZMod 2 :=
  ∑ a : Fin 3, W (mkEdge p u a i)

@[simp]
theorem leftPivotProfile_orderedWeights {N : Nat}
    (W : WeightsN N 3 (ZMod 2)) (p u : V N) (i : Fin 3) :
    leftPivotProfile (orderedWeights W) p u i =
      pivotProfile W p u i := by
  rfl

/-- The contribution in which the first pivot is matched to a fixed residual
vertex `u`, after both pivot colors are summed. -/
theorem sum_two_pivot_tail_term
    {N : Nat} (W : WeightsN N 3 (ZMod 2))
    (ι : V N → Fin 3) (p q u : V N) (L : List (V N))
    (hpL : p ∉ L) (hqL : q ∉ L)
    (huL : u ∈ L) (hL : L.Nodup) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      W (mkEdge p u a (setTwoColors ι p q a b u)) *
        pmSumList W (setTwoColors ι p q a b) ((q :: L).erase u)) =
      leftPivotProfile W p u (ι u) *
        nearPmSumList W ι
          (fun v => leftPivotProfile W q v (ι v)) (L.erase u) := by
  have hup : u ≠ p := by
    intro hup
    subst u
    exact hpL huL
  have huq : u ≠ q := by
    intro huq
    subst u
    exact hqL huL
  have hErase : (q :: L).erase u = q :: L.erase u := by
    apply List.erase_cons_tail
    simpa only [beq_iff_eq] using huq.symm
  have hColorL :
      ∀ (a b : Fin 3) v, v ∈ L →
        setTwoColors ι p q a b v = ι v := by
    intro a b v hv
    apply setTwoColors_of_ne
    · intro hvp
      subst v
      exact hpL hv
    · intro hvq
      subst v
      exact hqL hv
  have hExpanded :
      ∀ a b : Fin 3,
        W (mkEdge p u a (setTwoColors ι p q a b u)) *
            pmSumList W (setTwoColors ι p q a b) ((q :: L).erase u) =
          W (mkEdge p u a (ι u)) *
            ((L.erase u).map (fun v =>
              W (mkEdge q v b (ι v)) *
                pmSumList W ι ((L.erase u).erase v))).sum := by
    intro a b
    rw [hColorL a b u huL, hErase, pmSumList_cons]
    apply congrArg (fun z => W (mkEdge p u a (ι u)) * z)
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have hvL : v ∈ L := List.erase_subset hv
    rw [setTwoColors_right]
    rw [hColorL a b v hvL]
    apply congrArg (fun z => W (mkEdge q v b (ι v)) * z)
    apply pmSumList_coloring_congr
    intro y hy
    exact hColorL a b y (List.erase_subset (List.erase_subset hy))
  simp_rw [hExpanded]
  calc
    (∑ a : Fin 3, ∑ b : Fin 3,
        W (mkEdge p u a (ι u)) *
          ((L.erase u).map (fun v =>
            W (mkEdge q v b (ι v)) *
              pmSumList W ι ((L.erase u).erase v))).sum) =
        (∑ a : Fin 3, W (mkEdge p u a (ι u))) *
          (∑ b : Fin 3,
            ((L.erase u).map (fun v =>
              W (mkEdge q v b (ι v)) *
                pmSumList W ι ((L.erase u).erase v))).sum) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_mul]
    _ = (∑ a : Fin 3, W (mkEdge p u a (ι u))) *
          ((L.erase u).map (fun v =>
            (∑ b : Fin 3, W (mkEdge q v b (ι v))) *
              pmSumList W ι ((L.erase u).erase v))).sum := by
          congr 1
          rw [sum_list_map_sum_comm]
          apply congrArg List.sum
          apply List.map_congr_left
          intro v hv
          rw [Finset.sum_mul]
    _ = leftPivotProfile W p u (ι u) *
          nearPmSumList W ι
            (fun v => leftPivotProfile W q v (ι v)) (L.erase u) := by
          rw [nearPmSumList_eq_sum_erase W ι
            (fun v => leftPivotProfile W q v (ι v))
            (L.erase u) (hL.erase u)]
          rfl

/-- Pivot-first matching identity.  The left side sums the two pivot colors;
the right side consists of the pivot-edge term and one rank-two updated edge
on the residual list. -/
theorem sum_pmSumList_pivot_first
    {N : Nat} (W : WeightsN N 3 (ZMod 2))
    (ι : V N → Fin 3) (p q : V N) (L : List (V N))
    (hpq : p ≠ q) (hpL : p ∉ L) (hqL : q ∉ L)
    (hL : L.Nodup) (hEven : Even L.length) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      pmSumList W (setTwoColors ι p q a b) (p :: q :: L)) =
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge p q a b)) *
          pmSumList W ι L +
        markedPmSumList W
          (rankTwoColorWeights
            (leftPivotProfile W p) (leftPivotProfile W q)) ι 1 L := by
  have hColorL :
      ∀ (a b : Fin 3) v, v ∈ L →
        setTwoColors ι p q a b v = ι v := by
    intro a b v hv
    apply setTwoColors_of_ne
    · intro hvp
      subst v
      exact hpL hv
    · intro hvq
      subst v
      exact hqL hv
  have hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3,
        W (mkEdge p q
          (setTwoColors ι p q a b p)
          (setTwoColors ι p q a b q)) *
          pmSumList W (setTwoColors ι p q a b) L) =
        (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge p q a b)) *
          pmSumList W ι L := by
    simp_rw [setTwoColors_left ι p q _ _ hpq, setTwoColors_right]
    have hPm :
        ∀ a b : Fin 3,
          pmSumList W (setTwoColors ι p q a b) L =
            pmSumList W ι L := by
      intro a b
      exact pmSumList_coloring_congr W _ _ L (hColorL a b)
    simp_rw [hPm]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_mul]
  have hTail :
      (L.map (fun u =>
        ∑ a : Fin 3, ∑ b : Fin 3,
          W (mkEdge p u
            (setTwoColors ι p q a b p)
            (setTwoColors ι p q a b u)) *
            pmSumList W (setTwoColors ι p q a b)
              ((q :: L).erase u))).sum =
        markedPmSumList W
          (rankTwoColorWeights
            (leftPivotProfile W p) (leftPivotProfile W q)) ι 1 L := by
    have hEach :
        ∀ u ∈ L,
          (∑ a : Fin 3, ∑ b : Fin 3,
            W (mkEdge p u
              (setTwoColors ι p q a b p)
              (setTwoColors ι p q a b u)) *
              pmSumList W (setTwoColors ι p q a b)
                ((q :: L).erase u)) =
            leftPivotProfile W p u (ι u) *
              nearPmSumList W ι
                (fun v => leftPivotProfile W q v (ι v)) (L.erase u) := by
      intro u hu
      simp_rw [setTwoColors_left ι p q _ _ hpq]
      exact sum_two_pivot_tail_term W ι p q u L
        hpL hqL hu hL
    calc
      _ = (L.map (fun u =>
            leftPivotProfile W p u (ι u) *
              nearPmSumList W ι
                (fun v => leftPivotProfile W q v (ι v))
                (L.erase u))).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro u hu
              exact hEach u hu
      _ = markedPmSumList W
            (rankTwoVertexWeights
              (fun u => leftPivotProfile W p u (ι u))
              (fun u => leftPivotProfile W q u (ι u))) ι 1 L := by
              exact (markedPmSumList_rankTwo_eq_sum_near W ι
                (fun u => leftPivotProfile W p u (ι u))
                (fun u => leftPivotProfile W q u (ι u))
                L hL hEven).symm
      _ = _ :=
            (markedPmSumList_rankTwoColor_eq_vertex W
              (leftPivotProfile W p) (leftPivotProfile W q) ι L).symm
  simp_rw [pmSumList_cons]
  simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
  simp_rw [Finset.sum_add_distrib]
  rw [hPivot]
  congr 1
  calc
    (∑ a : Fin 3, ∑ b : Fin 3,
        (L.map (fun u =>
          W (mkEdge p u
            (setTwoColors ι p q a b p)
            (setTwoColors ι p q a b u)) *
              pmSumList W (setTwoColors ι p q a b)
                ((q :: L).erase u))).sum) =
        ∑ a : Fin 3,
          (L.map (fun u =>
            ∑ b : Fin 3,
              W (mkEdge p u
                (setTwoColors ι p q a b p)
                (setTwoColors ι p q a b u)) *
                  pmSumList W (setTwoColors ι p q a b)
                    ((q :: L).erase u))).sum := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [sum_list_map_sum_comm]
    _ = (L.map (fun u =>
          ∑ a : Fin 3, ∑ b : Fin 3,
            W (mkEdge p u
              (setTwoColors ι p q a b p)
              (setTwoColors ι p q a b u)) *
                pmSumList W (setTwoColors ι p q a b)
                  ((q :: L).erase u))).sum := by
          rw [sum_list_map_sum_comm]
    _ = _ := hTail

/-- When the all-color sum on the pivot edge is one, the rank-two updated
matching sum on the residual list is exactly the sum over all extensions of
the residual coloring to the two pivot vertices. -/
theorem pmSumList_contract_pivot_first
    {N : Nat} (W : WeightsN N 3 (ZMod 2))
    (ι : V N → Fin 3) (p q : V N) (L : List (V N))
    (hpq : p ≠ q) (hpL : p ∉ L) (hqL : q ∉ L)
    (hL : L.Nodup) (hEven : Even L.length)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge p q a b)) = 1) :
    pmSumList
        (fun e =>
          W e +
            rankTwoColorWeights
              (leftPivotProfile W p) (leftPivotProfile W q) e) ι L =
      ∑ a : Fin 3, ∑ b : Fin 3,
        pmSumList W (setTwoColors ι p q a b) (p :: q :: L) := by
  rw [pmSumList_add_rankTwo_color W ι
    (leftPivotProfile W p) (leftPivotProfile W q) L hL hEven]
  rw [sum_pmSumList_pivot_first W ι p q L
    hpq hpL hqL hL hEven]
  rw [hPivot, one_mul]

/-- The symmetric, pivot-first form of the contraction update. -/
def orderedContractionWeights {n : Nat}
    (W : WeightsN (n + 2) 3 (ZMod 2)) (q : V (n + 2)) :
    WeightsN (n + 2) 3 (ZMod 2) :=
  fun e =>
    orderedWeights W e +
      rankTwoColorWeights
        (leftPivotProfile (orderedWeights W) 0)
        (leftPivotProfile (orderedWeights W) q) e

/-- On an increasing residual list, the pivot-first symmetric update agrees
with `contractedWeights`, whose base edge is already in canonical order. -/
theorem pmSumList_orderedContraction_eq_contracted
    {n : Nat} (W : WeightsN (n + 2) 3 (ZMod 2))
    (q : V (n + 2)) (ι : V (n + 2) → Fin 3) :
    ∀ L : List (V (n + 2)), L.Pairwise (· < ·) →
      pmSumList (orderedContractionWeights W q) ι L =
        pmSumList (contractedWeights W q) ι L := by
  intro L
  generalize hn : L.length = m
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
      intro hPair
      cases L with
      | nil => rfl
      | cons v S =>
          rw [pmSumList_cons, pmSumList_cons]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          have hvx : v < x := (List.pairwise_cons.mp hPair).1 x hx
          have hEdge :
              orderedContractionWeights W q
                  (mkEdge v x (ι v) (ι x)) =
                contractedWeights W q
                  (mkEdge v x (ι v) (ι x)) := by
            change
              orderedWeight W v x (ι v) (ι x) +
                  rankTwoColorWeights
                    (leftPivotProfile (orderedWeights W) 0)
                    (leftPivotProfile (orderedWeights W) q)
                    (mkEdge v x (ι v) (ι x)) =
                W (mkEdge v x (ι v) (ι x)) +
                  rankTwoColorWeights
                    (pivotProfile W 0) (pivotProfile W q)
                    (mkEdge v x (ι v) (ι x))
            rw [orderedWeight_of_lt W v x (ι v) (ι x) hvx]
            rfl
          rw [hEdge]
          apply congrArg
            (fun z =>
              contractedWeights W q (mkEdge v x (ι v) (ι x)) * z)
          have hRestLength : (S.erase x).length < m := by
            have hErase := List.length_erase_add_one hx
            simp only [List.length_cons] at hn
            omega
          exact ih (S.erase x).length hRestLength
            (S.erase x) rfl ((List.pairwise_cons.mp hPair).2.erase x)

/-- The characteristic-two contraction identity in the original Formal
Conjectures orientation, before transporting the residual vertex type from a
sublist of `Fin (n+2)` to `Fin n`. -/
theorem pmSumList_contracted_eq_sum_extensions
    {n : Nat} (W : WeightsN (n + 2) 3 (ZMod 2))
    (q : V (n + 2)) (hq : q ≠ 0) (hEven : Even n)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1)
    (ι : V (n + 2) → Fin 3) :
    pmSumList (contractedWeights W q) ι (residualVertices q) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        pmSumN (n + 2) 3 W (setPivotColors ι q a b) := by
  have hZeroLtQ : (0 : V (n + 2)) < q := Fin.pos_iff_ne_zero.mpr hq
  have hOrderedPivot :
      (∑ a : Fin 3, ∑ b : Fin 3,
        orderedWeights W (mkEdge 0 q a b)) = 1 := by
    calc
      (∑ a : Fin 3, ∑ b : Fin 3,
          orderedWeights W (mkEdge 0 q a b)) =
          ∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            change orderedWeight W 0 q a b = W (mkEdge 0 q a b)
            exact orderedWeight_of_lt W 0 q a b hZeroLtQ
      _ = 1 := hPivot
  have hCore :=
    pmSumList_contract_pivot_first
      (orderedWeights W) ι 0 q (residualVertices q)
      hq.symm (zero_not_mem_residualVertices q)
      (pivot_not_mem_residualVertices q)
      (residualVertices_nodup q)
      (by simpa [residualVertices_length q hq] using hEven)
      hOrderedPivot
  change
    pmSumList (orderedContractionWeights W q) ι
        (residualVertices q) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        pmSumList (orderedWeights W)
          (setTwoColors ι 0 q a b)
          (0 :: q :: residualVertices q) at hCore
  have hLeft :
      pmSumList (orderedContractionWeights W q) ι
          (residualVertices q) =
        pmSumList (contractedWeights W q) ι
          (residualVertices q) :=
    pmSumList_orderedContraction_eq_contracted W q ι
      (residualVertices q) (residualVertices_pairwise_lt q)
  have hRight :
      ∀ a b : Fin 3,
        pmSumList (orderedWeights W)
            (setTwoColors ι 0 q a b)
            (0 :: q :: residualVertices q) =
          pmSumN (n + 2) 3 W (setPivotColors ι q a b) := by
    intro a b
    let κ := setTwoColors ι 0 q a b
    have hPerm :=
      pmSumList_perm (orderedWeights W) κ
        (orderedWeights_sym W κ)
        (vertices (n + 2)) (0 :: q :: residualVertices q)
        (vertices_nodup (n + 2))
        (vertices_perm_zero_pivot_residual q hq)
    have hCanonical :=
      pmSumList_orderedWeights_eq_of_pairwise_lt W κ
        (vertices (n + 2)) (vertices_pairwise_lt (n + 2))
    calc
      pmSumList (orderedWeights W) κ
          (0 :: q :: residualVertices q) =
          pmSumList (orderedWeights W) κ (vertices (n + 2)) :=
            hPerm.symm
      _ = pmSumList W κ (vertices (n + 2)) := hCanonical
      _ = pmSumN (n + 2) 3 W (setPivotColors ι q a b) := by
            rfl
  rw [← hLeft]
  rw [hCore]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  exact hRight a b

/-- A full coloring obtained by assigning the two pivot colors is constant
exactly when the pivot colors agree and every residual color has that common
value. -/
theorem allEqual_setPivotColors_iff
    {n : Nat} (ι : V (n + 2) → Fin 3)
    (q : V (n + 2)) (hq : q ≠ 0) (a b : Fin 3) :
    allEqual (setPivotColors ι q a b) ↔
      a = b ∧ ∀ v ∈ residualVertices q, ι v = a := by
  constructor
  · intro h
    have hAll :=
      (allEqual_iff_forall_eq (setPivotColors ι q a b)).mp h
    have hab : a = b := by
      simpa [setPivotColors, hq.symm] using
        hAll (0 : V (n + 2)) q
    refine ⟨hab, ?_⟩
    intro v hv
    have hv0 : v ≠ 0 := by
      intro hv0
      subst v
      exact zero_not_mem_residualVertices q hv
    have hvq : v ≠ q := by
      intro hvq
      subst v
      exact pivot_not_mem_residualVertices q hv
    simpa [setPivotColors, hv0, hvq, hq.symm] using
      hAll v (0 : V (n + 2))
  · rintro ⟨hab, hResidual⟩
    apply (allEqual_iff_forall_eq
      (setPivotColors ι q a b)).mpr
    have hEvery :
        ∀ u : V (n + 2), setPivotColors ι q a b u = a := by
      intro u
      have hu :
          u ∈ (0 :: q :: residualVertices q) :=
        (vertices_perm_zero_pivot_residual q hq).mem_iff.mp
          (mem_vertices u)
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu | hu
      · subst u
        simp [setPivotColors, hq.symm]
      · subst u
        simp [setPivotColors, hab]
      · have hu0 : u ≠ 0 := by
          intro hu0
          subst u
          exact zero_not_mem_residualVertices q hu
        have huq : u ≠ q := by
          intro huq
          subst u
          exact pivot_not_mem_residualVertices q hu
        simpa [setPivotColors, hu0, huq] using hResidual u hu
    intro u v
    exact (hEvery u).trans (hEvery v).symm

/-- The three diagonal pairs in `Fin 3 × Fin 3` contribute one modulo two. -/
theorem sum_equal_pair_indicator_zmod2 :
    (∑ a : Fin 3, ∑ b : Fin 3,
      if a = b then (1 : ZMod 2) else 0) = 1 := by
  decide

/-- For a fixed color, exactly one ordered color pair has both entries equal
to it. -/
theorem sum_fixed_equal_pair_indicator_zmod2 (c : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      if a = b ∧ c = a then (1 : ZMod 2) else 0) = 1 := by
  fin_cases c <;> decide

/-- Summing the monochromatic indicators over the two pivot colors leaves
exactly the monochromatic indicator on the residual list. -/
theorem sum_allEqual_setPivotColors_indicator
    {n : Nat} (ι : V (n + 2) → Fin 3)
    (q : V (n + 2)) (hq : q ≠ 0) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      if allEqual (setPivotColors ι q a b)
        then (1 : ZMod 2) else 0) =
      if allEqualList ι (residualVertices q)
        then (1 : ZMod 2) else 0 := by
  simp_rw [allEqual_setPivotColors_iff ι q hq]
  cases hL : residualVertices q with
  | nil =>
      simp only [allEqualList, List.isChain_nil, if_true,
        List.not_mem_nil, IsEmpty.forall_iff]
      simpa using sum_equal_pair_indicator_zmod2
  | cons c S =>
      by_cases hEq : allEqualList ι (c :: S)
      · have hPair :=
          (allEqualList_iff_forall_mem_eq ι (c :: S)).mp hEq
        have hCommon :
            ∀ a : Fin 3,
              (∀ v ∈ c :: S, ι v = a) ↔ ι c = a := by
          intro a
          constructor
          · intro h
            exact h c (by simp)
          · intro hca v hv
            exact (hPair v hv c (by simp)).trans hca
        simp only [hEq, if_true]
        simp_rw [hCommon]
        exact sum_fixed_equal_pair_indicator_zmod2 (ι c)
      · have hNoCommon :
            ∀ a : Fin 3, ¬(∀ v ∈ c :: S, ι v = a) := by
          intro a hCommon
          apply hEq
          apply (allEqualList_iff_forall_mem_eq ι (c :: S)).mpr
          intro u hu v hv
          exact (hCommon u hu).trans (hCommon v hv).symm
        simp only [hEq, if_false, hNoCommon, and_false]
        simp

/-- The contracted weights satisfy the monochromatic equation system on the
residual vertex list (still regarded as vertices of the ambient graph). -/
theorem contracted_eqSystem_on_residual
    {n : Nat} (W : WeightsN (n + 2) 3 (ZMod 2))
    (hW : EqSystemN (n + 2) 3 W)
    (q : V (n + 2)) (hq : q ≠ 0) (hEven : Even n)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1)
    (ι : V (n + 2) → Fin 3) :
    pmSumList (contractedWeights W q) ι (residualVertices q) =
      if allEqualList ι (residualVertices q)
        then (1 : ZMod 2) else 0 := by
  rw [pmSumList_contracted_eq_sum_extensions
    W q hq hEven hPivot ι]
  calc
    (∑ a : Fin 3, ∑ b : Fin 3,
        pmSumN (n + 2) 3 W (setPivotColors ι q a b)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          if allEqual (setPivotColors ι q a b)
            then (1 : ZMod 2) else 0 := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              exact hW (setPivotColors ι q a b)
    _ = _ := sum_allEqual_setPivotColors_indicator ι q hq

end QuantumLean


/-! ## Inlined module: QuantumLean.Transport -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Transport from the residual list to `Fin n`

The contraction identity first produces weights on a length-`n` sublist of
the ambient `Fin (n+2)`.  This module enumerates that list in order and pulls
the weights back to the vertex type `Fin n`.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- The `u`-th vertex of the ordered residual list. -/
def residualVertex {n : Nat} (q : V (n + 2)) (hq : q ≠ 0)
    (u : V n) : V (n + 2) :=
  (residualVertices q).get
    ⟨u.val, by
      rw [residualVertices_length q hq]
      exact u.isLt⟩

/-- Enumerating `Fin n` by `residualVertex` recovers the residual list
exactly, including its order. -/
theorem vertices_map_residualVertex {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) :
    (vertices n).map (residualVertex q hq) = residualVertices q := by
  rw [vertices_eq_finRange, ← List.ofFn_eq_map]
  apply List.ext_getElem
  · simp [residualVertices_length q hq]
  · intro i hiLeft hiRight
    simp [residualVertex]

/-- The residual enumeration is injective. -/
theorem residualVertex_injective {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) :
    Function.Injective (residualVertex q hq) := by
  apply List.nodup_ofFn.mp
  rw [List.ofFn_eq_map, ← vertices_eq_finRange]
  rw [vertices_map_residualVertex q hq]
  exact residualVertices_nodup q

/-- The ordered residual enumeration is strictly increasing. -/
theorem residualVertex_strictMono {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) :
    StrictMono (residualVertex q hq) := by
  intro u v huv
  unfold residualVertex
  apply (residualVertices_pairwise_lt q).rel_get_of_lt
  exact huv

/-- Pull an ambient weight function back along an injective vertex map. -/
def pullbackWeights {M N D : Nat}
    (W : WeightsN N D (ZMod 2)) (f : V M → V N) :
    WeightsN M D (ZMod 2) :=
  fun e => W (mkEdge (f e.u) (f e.v) e.i e.j)

/-- Recursive matching sums commute with an injective relabelling of the
vertex list. -/
theorem pmSumList_pullback
    {M N D : Nat} (W : WeightsN N D (ZMod 2))
    (f : V M → V N) (hf : Function.Injective f)
    (ι : V M → Fin D) (κ : V N → Fin D)
    (hColor : ∀ u, κ (f u) = ι u) :
    ∀ L : List (V M),
      pmSumList (pullbackWeights W f) ι L =
        pmSumList W κ (L.map f) := by
  intro L
  generalize hn : L.length = m
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
      cases L with
      | nil => rfl
      | cons v S =>
          rw [pmSumList_cons]
          simp only [List.map_cons]
          rw [pmSumList_cons]
          simp only [List.map_map, Function.comp_def]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          change
            W (mkEdge (f v) (f x) (ι v) (ι x)) *
                pmSumList (pullbackWeights W f) ι (S.erase x) =
              W (mkEdge (f v) (f x) (κ (f v)) (κ (f x))) *
                pmSumList W κ ((S.map f).erase (f x))
          rw [hColor v, hColor x, ← List.map_erase hf]
          apply congrArg
            (fun z => W (mkEdge (f v) (f x) (ι v) (ι x)) * z)
          have hRestLength : (S.erase x).length < m := by
            have hErase := List.length_erase_add_one hx
            simp only [List.length_cons] at hn
            omega
          exact ih (S.erase x).length hRestLength
            (S.erase x) rfl

/-- Pull the contracted ambient weights back to `Fin n`. -/
def reducedWeights {n : Nat}
    (W : WeightsN (n + 2) 3 (ZMod 2))
    (q : V (n + 2)) (hq : q ≠ 0) :
    WeightsN n 3 (ZMod 2) :=
  pullbackWeights (contractedWeights W q) (residualVertex q hq)

/-- Extend a coloring of `Fin n` arbitrarily outside the residual vertices. -/
noncomputable def extendResidualColor {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) (ι : V n → Fin 3) :
    V (n + 2) → Fin 3 :=
  Function.extend (residualVertex q hq) ι (fun _ => 0)

@[simp]
theorem extendResidualColor_apply {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) (ι : V n → Fin 3)
    (u : V n) :
    extendResidualColor q hq ι (residualVertex q hq u) = ι u := by
  exact (residualVertex_injective q hq).extend_apply ι (fun _ => 0) u

/-- Monochromaticity is preserved by the ordered residual enumeration. -/
theorem allEqualList_extendResidualColor_iff {n : Nat}
    (q : V (n + 2)) (hq : q ≠ 0) (ι : V n → Fin 3) :
    allEqualList (extendResidualColor q hq ι) (residualVertices q) ↔
      allEqual ι := by
  rw [allEqualList_iff_forall_mem_eq,
    allEqual_iff_forall_eq]
  constructor
  · intro h u v
    have hu :
        residualVertex q hq u ∈ residualVertices q := by
      rw [← vertices_map_residualVertex q hq]
      exact List.mem_map.mpr ⟨u, mem_vertices u, rfl⟩
    have hv :
        residualVertex q hq v ∈ residualVertices q := by
      rw [← vertices_map_residualVertex q hq]
      exact List.mem_map.mpr ⟨v, mem_vertices v, rfl⟩
    simpa using h (residualVertex q hq u) hu
      (residualVertex q hq v) hv
  · intro h x hx y hy
    rw [← vertices_map_residualVertex q hq] at hx hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    simpa using h u v

/-- A specified color-sum-one edge incident to vertex zero contracts to an
`EqSystemN` solution on the residual vertex type. -/
theorem eqSystem_contract_at_zero_zmod2
    {n : Nat} (hEven : Even n)
    (W : WeightsN (n + 2) 3 (ZMod 2))
    (hW : EqSystemN (n + 2) 3 W)
    (q : V (n + 2)) (hq : q ≠ 0)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1) :
    EqSystemN n 3 (reducedWeights W q hq) := by
  intro ι
  let κ := extendResidualColor q hq ι
  have hPull :=
    pmSumList_pullback
      (contractedWeights W q)
      (residualVertex q hq)
      (residualVertex_injective q hq)
      ι κ (fun u => extendResidualColor_apply q hq ι u)
      (vertices n)
  rw [vertices_map_residualVertex q hq] at hPull
  have hResidual :=
    contracted_eqSystem_on_residual
      W hW q hq hEven hPivot κ
  unfold pmSumN
  change
    pmSumList
        (pullbackWeights (contractedWeights W q) (residualVertex q hq))
        ι (vertices n) =
      if allEqual ι then (1 : ZMod 2) else 0
  rw [hPull, hResidual]
  have hMono :=
    allEqualList_extendResidualColor_iff q hq ι
  by_cases hι : allEqual ι
  · have hκ : allEqualList κ (residualVertices q) := hMono.mpr hι
    simp [hι, hκ]
  · have hκ : ¬allEqualList κ (residualVertices q) := by
      intro hκ
      exact hι (hMono.mp hκ)
    simp [hι, hκ]

/-- The general characteristic-two contraction theorem on the actual Formal
Conjectures `EqSystemN` type. -/
theorem eqSystem_contract_two_zmod2
    {n : Nat} (hEven : Even n)
    (W : WeightsN (n + 2) 3 (ZMod 2))
    (hW : EqSystemN (n + 2) 3 W) :
    ∃ W' : WeightsN n 3 (ZMod 2), EqSystemN n 3 W' := by
  obtain ⟨q, hq, hPivot⟩ := exists_colorSum_pivot_zero W hW
  exact ⟨reducedWeights W q hq,
    eqSystem_contract_at_zero_zmod2 hEven W hW q hq hPivot⟩

end QuantumLean


/-! ## Inlined module: QuantumLean.Iteration -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Iterating the characteristic-two contraction

The one-step theorem in `Transport` lowers an even residual size by two.
This module packages the induction which lowers every even size at least six
to the six-vertex base.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Iterate the contraction from `6 + 2*k` vertices down to six vertices. -/
theorem eqSystem_contract_iterate_from_six_zmod2 :
    ∀ k : Nat,
      (∃ W : WeightsN (6 + 2 * k) 3 (ZMod 2),
        EqSystemN (6 + 2 * k) 3 W) →
      ∃ W₆ : WeightsN 6 3 (ZMod 2), EqSystemN 6 3 W₆ := by
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      intro hSucc
      have hSize :
          6 + 2 * Nat.succ k = (6 + 2 * k) + 2 := by
        omega
      have hSucc' :
          ∃ W : WeightsN ((6 + 2 * k) + 2) 3 (ZMod 2),
            EqSystemN ((6 + 2 * k) + 2) 3 W :=
        hSize ▸ hSucc
      obtain ⟨W, hW⟩ := hSucc'
      have hEven : Even (6 + 2 * k) := by
        refine ⟨3 + k, ?_⟩
        omega
      have hOne :
          ∃ W' : WeightsN (6 + 2 * k) 3 (ZMod 2),
            EqSystemN (6 + 2 * k) 3 W' := by
        exact eqSystem_contract_two_zmod2 hEven W hW
      exact ih hOne

/-- Every even `N ≥ 6` can be written as `6 + 2*k`. -/
theorem exists_eq_six_add_twice {N : Nat}
    (hEven : Even N) (hSix : 6 ≤ N) :
    ∃ k : Nat, N = 6 + 2 * k := by
  obtain ⟨m, hm⟩ := hEven
  refine ⟨m - 3, ?_⟩
  omega

/-- Any `ZMod 2` solution at an even number of vertices at least six
contracts to a six-vertex solution. -/
theorem eqSystem_contract_to_six_zmod2
    {N : Nat} (hEven : Even N) (hSix : 6 ≤ N)
    (W : WeightsN N 3 (ZMod 2)) (hW : EqSystemN N 3 W) :
    ∃ W₆ : WeightsN 6 3 (ZMod 2), EqSystemN 6 3 W₆ := by
  obtain ⟨k, rfl⟩ := exists_eq_six_add_twice hEven hSix
  exact eqSystem_contract_iterate_from_six_zmod2 k ⟨W, hW⟩

/-- Once the six-vertex base is unavailable, no even solution with at least
six vertices can exist over `ZMod 2`. -/
theorem no_eqSystem_zmod2_of_no_six
    (hBase :
      ¬ ∃ W₆ : WeightsN 6 3 (ZMod 2), EqSystemN 6 3 W₆)
    {N : Nat} (hEven : Even N) (hSix : 6 ≤ N) :
    ¬ ∃ W : WeightsN N 3 (ZMod 2), EqSystemN N 3 W := by
  rintro ⟨W, hW⟩
  exact hBase (eqSystem_contract_to_six_zmod2 hEven hSix W hW)

end QuantumLean


/-! ## Inlined module: QuantumLean.FourVertexCNF -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Propositional encoding of the four-vertex equation system

This module reconstructs, inside Lean, the normalized 378-variable CNF used
for the exact classification of `EqSystemN 4 3` over `ZMod 2`.
-/

open Sat

namespace QuantumLean.FourVertexCNF

def literalDecEq : DecidableEq Sat.Literal
  | .pos a, .pos b =>
      match decEq a b with
      | isTrue h => isTrue (by cases h; rfl)
      | isFalse h => isFalse (fun hab => by cases hab; exact h rfl)
  | .neg a, .neg b =>
      match decEq a b with
      | isTrue h => isTrue (by cases h; rfl)
      | isFalse h => isFalse (fun hab => by cases hab; exact h rfl)
  | .pos _, .neg _ => isFalse (by intro h; cases h)
  | .neg _, .pos _ => isFalse (by intro h; cases h)

def clauseDecEq : DecidableEq Sat.Clause := by
  letI : DecidableEq Sat.Literal := literalDecEq
  unfold Sat.Clause
  infer_instance

def pos (n : Nat) : Sat.Literal := .pos n
def neg (n : Nat) : Sat.Literal := .neg n

def and2Fmla (output a b : Nat) : Sat.Fmla := [
  [neg output, pos a],
  [neg output, pos b],
  [pos output, neg a, neg b]
]

def parity3Fmla (activation x y z : Nat) (target : Bool) : Sat.Fmla :=
  if target then [
    [neg activation, pos x, pos y, pos z],
    [neg activation, pos x, neg y, neg z],
    [neg activation, neg x, pos y, neg z],
    [neg activation, neg x, neg y, pos z]
  ] else [
    [neg activation, neg x, neg y, neg z],
    [neg activation, neg x, pos y, pos z],
    [neg activation, pos x, neg y, pos z],
    [neg activation, pos x, pos y, neg z]
  ]

def endpoints : Array (Nat × Nat) :=
  #[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def matchingEdges : Array (Array Nat) :=
  #[#[0, 5], #[1, 4], #[2, 3]]

def colour (colouring vertex : Nat) : Nat :=
  colouring / (3 ^ (3 - vertex)) % 3

def supportVar (edge left right : Nat) : Nat :=
  9 * edge + 3 * left + right

def factorVar (colouring matching factor : Nat) : Nat :=
  let edge := (matchingEdges[matching]!).getD factor 0
  let pair := endpoints[edge]!
  supportVar edge (colour colouring pair.1) (colour colouring pair.2)

def termVar (colouring matching : Nat) : Nat :=
  54 + 4 * colouring + matching

def activationVar (colouring : Nat) : Nat :=
  54 + 4 * colouring + 3

def target (colouring : Nat) : Bool :=
  colouring == 0 || colouring == 40 || colouring == 80

def permutations : Array (Array Nat) :=
  #[#[0, 1, 2], #[0, 2, 1], #[1, 0, 2],
    #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]]

def canonicalOnes (permutation : Array Nat) : List Nat :=
  (List.range 3).flatMap fun color =>
    let matching := permutation.getD color 0
    matchingEdges[matching]!.toList.map fun edge =>
      supportVar edge color color

def structuredExclusionClause (permutation : Array Nat) : Sat.Clause :=
  (List.range 54).map fun variableIndex =>
    if (canonicalOnes permutation).contains variableIndex then
      neg variableIndex
    else
      pos variableIndex

def exclusionClause (permutation : Array Nat) : Sat.Clause :=
  structuredExclusionClause permutation

def structuredEquationFmla (coloring : Nat) : Sat.Fmla :=
  ((List.range 3).flatMap fun matching =>
      and2Fmla
        (termVar coloring matching)
        (factorVar coloring matching 0)
        (factorVar coloring matching 1))
  ++ parity3Fmla
      (activationVar coloring)
      (termVar coloring 0)
      (termVar coloring 1)
      (termVar coloring 2)
      (target coloring)

def structuredClassificationFmla : Sat.Fmla :=
  let equations : Sat.Fmla :=
    (List.range 81).flatMap structuredEquationFmla
  let activations : Sat.Fmla :=
    (List.range 81).map fun coloring =>
      ([pos (activationVar coloring)] : Sat.Clause)
  let exclusions : Sat.Fmla :=
    permutations.toList.map structuredExclusionClause
  equations ++ activations ++ exclusions

def buildClassificationFmla : Sat.Fmla :=
  structuredClassificationFmla

theorem structuredClassificationFmla_eq :
    structuredClassificationFmla = buildClassificationFmla := by
  rfl

end QuantumLean.FourVertexCNF


/-! ## Inlined module: QuantumLean.FourVertexCertificates -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Kernel-only certificates for the four-vertex classification

For a four-vertex, three-colour solution over `ZMod 2`, choose one supported
monochromatic perfect matching in each colour.  Up to vertex and colour
permutations, the ordered triple of matchings has one of three equality
patterns:

* all three matchings are equal;
* exactly two matchings are equal;
* all three matchings are distinct.

The first two branches are inconsistent.  In the third branch the complete
54-bit weight assignment is forced to be the corresponding coloured
one-factorisation of `K₄`.

The three facts below are propositional certificates for those normalized
claims.  `lrat_proof` translates each checked LRAT trace to an ordinary Lean
proof term at elaboration time.  No certificate parser or checker remains in
the theorem, and no `native_decide`, `Lean.ofReduceBool`, or
`Lean.trustCompiler` axiom is used.

The semantic bridge from these propositional theorems to the official
`EqSystemN 4 3` definition is kept in the next module.
-/

namespace QuantumLean.FourVertexCertificates

-- Direct classification: the equation system cannot avoid all six coloured
-- one-factorisations.
public_lrat_fmla completeClassification
  "p cnf 378 1140\n-55 1 0\n-55 46 0\n55 -1 -46 0\n-56 10 0\n-56 37 0\n56 -10 -37 0\n-57 19 0\n-57 28 0\n57 -19 -28 0\n-58 55 56 57 0\n-58 55 -56 -57 0\n-58 -55 56 -57 0\n-58 -55 -56 57 0\n-59 1 0\n-59 47 0\n59 -1 -47 0\n-60 10 0\n-60 38 0\n60 -10 -38 0\n-61 20 0\n-61 28 0\n61 -20 -28 0\n-62 -59 -60 -61 0\n-62 -59 60 61 0\n-62 59 -60 61 0\n-62 59 60 -61 0\n-63 1 0\n-63 48 0\n63 -1 -48 0\n-64 10 0\n-64 39 0\n64 -10 -39 0\n-65 21 0\n-65 28 0\n65 -21 -28 0\n-66 -63 -64 -65 0\n-66 -63 64 65 0\n-66 63 -64 65 0\n-66 63 64 -65 0\n-67 1 0\n-67 49 0\n67 -1 -49 0\n-68 11 0\n-68 37 0\n68 -11 -37 0\n-69 19 0\n-69 29 0\n69 -19 -29 0\n-70 -67 -68 -69 0\n-70 -67 68 69 0\n-70 67 -68 69 0\n-70 67 68 -69 0\n-71 1 0\n-71 50 0\n71 -1 -50 0\n-72 11 0\n-72 38 0\n72 -11 -38 0\n-73 20 0\n-73 29 0\n73 -20 -29 0\n-74 -71 -72 -73 0\n-74 -71 72 73 0\n-74 71 -72 73 0\n-74 71 72 -73 0\n-75 1 0\n-75 51 0\n75 -1 -51 0\n-76 11 0\n-76 39 0\n76 -11 -39 0\n-77 21 0\n-77 29 0\n77 -21 -29 0\n-78 -75 -76 -77 0\n-78 -75 76 77 0\n-78 75 -76 77 0\n-78 75 76 -77 0\n-79 1 0\n-79 52 0\n79 -1 -52 0\n-80 12 0\n-80 37 0\n80 -12 -37 0\n-81 19 0\n-81 30 0\n81 -19 -30 0\n-82 -79 -80 -81 0\n-82 -79 80 81 0\n-82 79 -80 81 0\n-82 79 80 -81 0\n-83 1 0\n-83 53 0\n83 -1 -53 0\n-84 12 0\n-84 38 0\n84 -12 -38 0\n-85 20 0\n-85 30 0\n85 -20 -30 0\n-86 -83 -84 -85 0\n-86 -83 84 85 0\n-86 83 -84 85 0\n-86 83 84 -85 0\n-87 1 0\n-87 54 0\n87 -1 -54 0\n-88 12 0\n-88 39 0\n88 -12 -39 0\n-89 21 0\n-89 30 0\n89 -21 -30 0\n-90 -87 -88 -89 0\n-90 -87 88 89 0\n-90 87 -88 89 0\n-90 87 88 -89 0\n-91 2 0\n-91 46 0\n91 -2 -46 0\n-92 10 0\n-92 40 0\n92 -10 -40 0\n-93 19 0\n-93 31 0\n93 -19 -31 0\n-94 -91 -92 -93 0\n-94 -91 92 93 0\n-94 91 -92 93 0\n-94 91 92 -93 0\n-95 2 0\n-95 47 0\n95 -2 -47 0\n-96 10 0\n-96 41 0\n96 -10 -41 0\n-97 20 0\n-97 31 0\n97 -20 -31 0\n-98 -95 -96 -97 0\n-98 -95 96 97 0\n-98 95 -96 97 0\n-98 95 96 -97 0\n-99 2 0\n-99 48 0\n99 -2 -48 0\n-100 10 0\n-100 42 0\n100 -10 -42 0\n-101 21 0\n-101 31 0\n101 -21 -31 0\n-102 -99 -100 -101 0\n-102 -99 100 101 0\n-102 99 -100 101 0\n-102 99 100 -101 0\n-103 2 0\n-103 49 0\n103 -2 -49 0\n-104 11 0\n-104 40 0\n104 -11 -40 0\n-105 19 0\n-105 32 0\n105 -19 -32 0\n-106 -103 -104 -105 0\n-106 -103 104 105 0\n-106 103 -104 105 0\n-106 103 104 -105 0\n-107 2 0\n-107 50 0\n107 -2 -50 0\n-108 11 0\n-108 41 0\n108 -11 -41 0\n-109 20 0\n-109 32 0\n109 -20 -32 0\n-110 -107 -108 -109 0\n-110 -107 108 109 0\n-110 107 -108 109 0\n-110 107 108 -109 0\n-111 2 0\n-111 51 0\n111 -2 -51 0\n-112 11 0\n-112 42 0\n112 -11 -42 0\n-113 21 0\n-113 32 0\n113 -21 -32 0\n-114 -111 -112 -113 0\n-114 -111 112 113 0\n-114 111 -112 113 0\n-114 111 112 -113 0\n-115 2 0\n-115 52 0\n115 -2 -52 0\n-116 12 0\n-116 40 0\n116 -12 -40 0\n-117 19 0\n-117 33 0\n117 -19 -33 0\n-118 -115 -116 -117 0\n-118 -115 116 117 0\n-118 115 -116 117 0\n-118 115 116 -117 0\n-119 2 0\n-119 53 0\n119 -2 -53 0\n-120 12 0\n-120 41 0\n120 -12 -41 0\n-121 20 0\n-121 33 0\n121 -20 -33 0\n-122 -119 -120 -121 0\n-122 -119 120 121 0\n-122 119 -120 121 0\n-122 119 120 -121 0\n-123 2 0\n-123 54 0\n123 -2 -54 0\n-124 12 0\n-124 42 0\n124 -12 -42 0\n-125 21 0\n-125 33 0\n125 -21 -33 0\n-126 -123 -124 -125 0\n-126 -123 124 125 0\n-126 123 -124 125 0\n-126 123 124 -125 0\n-127 3 0\n-127 46 0\n127 -3 -46 0\n-128 10 0\n-128 43 0\n128 -10 -43 0\n-129 19 0\n-129 34 0\n129 -19 -34 0\n-130 -127 -128 -129 0\n-130 -127 128 129 0\n-130 127 -128 129 0\n-130 127 128 -129 0\n-131 3 0\n-131 47 0\n131 -3 -47 0\n-132 10 0\n-132 44 0\n132 -10 -44 0\n-133 20 0\n-133 34 0\n133 -20 -34 0\n-134 -131 -132 -133 0\n-134 -131 132 133 0\n-134 131 -132 133 0\n-134 131 132 -133 0\n-135 3 0\n-135 48 0\n135 -3 -48 0\n-136 10 0\n-136 45 0\n136 -10 -45 0\n-137 21 0\n-137 34 0\n137 -21 -34 0\n-138 -135 -136 -137 0\n-138 -135 136 137 0\n-138 135 -136 137 0\n-138 135 136 -137 0\n-139 3 0\n-139 49 0\n139 -3 -49 0\n-140 11 0\n-140 43 0\n140 -11 -43 0\n-141 19 0\n-141 35 0\n141 -19 -35 0\n-142 -139 -140 -141 0\n-142 -139 140 141 0\n-142 139 -140 141 0\n-142 139 140 -141 0\n-143 3 0\n-143 50 0\n143 -3 -50 0\n-144 11 0\n-144 44 0\n144 -11 -44 0\n-145 20 0\n-145 35 0\n145 -20 -35 0\n-146 -143 -144 -145 0\n-146 -143 144 145 0\n-146 143 -144 145 0\n-146 143 144 -145 0\n-147 3 0\n-147 51 0\n147 -3 -51 0\n-148 11 0\n-148 45 0\n148 -11 -45 0\n-149 21 0\n-149 35 0\n149 -21 -35 0\n-150 -147 -148 -149 0\n-150 -147 148 149 0\n-150 147 -148 149 0\n-150 147 148 -149 0\n-151 3 0\n-151 52 0\n151 -3 -52 0\n-152 12 0\n-152 43 0\n152 -12 -43 0\n-153 19 0\n-153 36 0\n153 -19 -36 0\n-154 -151 -152 -153 0\n-154 -151 152 153 0\n-154 151 -152 153 0\n-154 151 152 -153 0\n-155 3 0\n-155 53 0\n155 -3 -53 0\n-156 12 0\n-156 44 0\n156 -12 -44 0\n-157 20 0\n-157 36 0\n157 -20 -36 0\n-158 -155 -156 -157 0\n-158 -155 156 157 0\n-158 155 -156 157 0\n-158 155 156 -157 0\n-159 3 0\n-159 54 0\n159 -3 -54 0\n-160 12 0\n-160 45 0\n160 -12 -45 0\n-161 21 0\n-161 36 0\n161 -21 -36 0\n-162 -159 -160 -161 0\n-162 -159 160 161 0\n-162 159 -160 161 0\n-162 159 160 -161 0\n-163 4 0\n-163 46 0\n163 -4 -46 0\n-164 13 0\n-164 37 0\n164 -13 -37 0\n-165 22 0\n-165 28 0\n165 -22 -28 0\n-166 -163 -164 -165 0\n-166 -163 164 165 0\n-166 163 -164 165 0\n-166 163 164 -165 0\n-167 4 0\n-167 47 0\n167 -4 -47 0\n-168 13 0\n-168 38 0\n168 -13 -38 0\n-169 23 0\n-169 28 0\n169 -23 -28 0\n-170 -167 -168 -169 0\n-170 -167 168 169 0\n-170 167 -168 169 0\n-170 167 168 -169 0\n-171 4 0\n-171 48 0\n171 -4 -48 0\n-172 13 0\n-172 39 0\n172 -13 -39 0\n-173 24 0\n-173 28 0\n173 -24 -28 0\n-174 -171 -172 -173 0\n-174 -171 172 173 0\n-174 171 -172 173 0\n-174 171 172 -173 0\n-175 4 0\n-175 49 0\n175 -4 -49 0\n-176 14 0\n-176 37 0\n176 -14 -37 0\n-177 22 0\n-177 29 0\n177 -22 -29 0\n-178 -175 -176 -177 0\n-178 -175 176 177 0\n-178 175 -176 177 0\n-178 175 176 -177 0\n-179 4 0\n-179 50 0\n179 -4 -50 0\n-180 14 0\n-180 38 0\n180 -14 -38 0\n-181 23 0\n-181 29 0\n181 -23 -29 0\n-182 -179 -180 -181 0\n-182 -179 180 181 0\n-182 179 -180 181 0\n-182 179 180 -181 0\n-183 4 0\n-183 51 0\n183 -4 -51 0\n-184 14 0\n-184 39 0\n184 -14 -39 0\n-185 24 0\n-185 29 0\n185 -24 -29 0\n-186 -183 -184 -185 0\n-186 -183 184 185 0\n-186 183 -184 185 0\n-186 183 184 -185 0\n-187 4 0\n-187 52 0\n187 -4 -52 0\n-188 15 0\n-188 37 0\n188 -15 -37 0\n-189 22 0\n-189 30 0\n189 -22 -30 0\n-190 -187 -188 -189 0\n-190 -187 188 189 0\n-190 187 -188 189 0\n-190 187 188 -189 0\n-191 4 0\n-191 53 0\n191 -4 -53 0\n-192 15 0\n-192 38 0\n192 -15 -38 0\n-193 23 0\n-193 30 0\n193 -23 -30 0\n-194 -191 -192 -193 0\n-194 -191 192 193 0\n-194 191 -192 193 0\n-194 191 192 -193 0\n-195 4 0\n-195 54 0\n195 -4 -54 0\n-196 15 0\n-196 39 0\n196 -15 -39 0\n-197 24 0\n-197 30 0\n197 -24 -30 0\n-198 -195 -196 -197 0\n-198 -195 196 197 0\n-198 195 -196 197 0\n-198 195 196 -197 0\n-199 5 0\n-199 46 0\n199 -5 -46 0\n-200 13 0\n-200 40 0\n200 -13 -40 0\n-201 22 0\n-201 31 0\n201 -22 -31 0\n-202 -199 -200 -201 0\n-202 -199 200 201 0\n-202 199 -200 201 0\n-202 199 200 -201 0\n-203 5 0\n-203 47 0\n203 -5 -47 0\n-204 13 0\n-204 41 0\n204 -13 -41 0\n-205 23 0\n-205 31 0\n205 -23 -31 0\n-206 -203 -204 -205 0\n-206 -203 204 205 0\n-206 203 -204 205 0\n-206 203 204 -205 0\n-207 5 0\n-207 48 0\n207 -5 -48 0\n-208 13 0\n-208 42 0\n208 -13 -42 0\n-209 24 0\n-209 31 0\n209 -24 -31 0\n-210 -207 -208 -209 0\n-210 -207 208 209 0\n-210 207 -208 209 0\n-210 207 208 -209 0\n-211 5 0\n-211 49 0\n211 -5 -49 0\n-212 14 0\n-212 40 0\n212 -14 -40 0\n-213 22 0\n-213 32 0\n213 -22 -32 0\n-214 -211 -212 -213 0\n-214 -211 212 213 0\n-214 211 -212 213 0\n-214 211 212 -213 0\n-215 5 0\n-215 50 0\n215 -5 -50 0\n-216 14 0\n-216 41 0\n216 -14 -41 0\n-217 23 0\n-217 32 0\n217 -23 -32 0\n-218 215 216 217 0\n-218 215 -216 -217 0\n-218 -215 216 -217 0\n-218 -215 -216 217 0\n-219 5 0\n-219 51 0\n219 -5 -51 0\n-220 14 0\n-220 42 0\n220 -14 -42 0\n-221 24 0\n-221 32 0\n221 -24 -32 0\n-222 -219 -220 -221 0\n-222 -219 220 221 0\n-222 219 -220 221 0\n-222 219 220 -221 0\n-223 5 0\n-223 52 0\n223 -5 -52 0\n-224 15 0\n-224 40 0\n224 -15 -40 0\n-225 22 0\n-225 33 0\n225 -22 -33 0\n-226 -223 -224 -225 0\n-226 -223 224 225 0\n-226 223 -224 225 0\n-226 223 224 -225 0\n-227 5 0\n-227 53 0\n227 -5 -53 0\n-228 15 0\n-228 41 0\n228 -15 -41 0\n-229 23 0\n-229 33 0\n229 -23 -33 0\n-230 -227 -228 -229 0\n-230 -227 228 229 0\n-230 227 -228 229 0\n-230 227 228 -229 0\n-231 5 0\n-231 54 0\n231 -5 -54 0\n-232 15 0\n-232 42 0\n232 -15 -42 0\n-233 24 0\n-233 33 0\n233 -24 -33 0\n-234 -231 -232 -233 0\n-234 -231 232 233 0\n-234 231 -232 233 0\n-234 231 232 -233 0\n-235 6 0\n-235 46 0\n235 -6 -46 0\n-236 13 0\n-236 43 0\n236 -13 -43 0\n-237 22 0\n-237 34 0\n237 -22 -34 0\n-238 -235 -236 -237 0\n-238 -235 236 237 0\n-238 235 -236 237 0\n-238 235 236 -237 0\n-239 6 0\n-239 47 0\n239 -6 -47 0\n-240 13 0\n-240 44 0\n240 -13 -44 0\n-241 23 0\n-241 34 0\n241 -23 -34 0\n-242 -239 -240 -241 0\n-242 -239 240 241 0\n-242 239 -240 241 0\n-242 239 240 -241 0\n-243 6 0\n-243 48 0\n243 -6 -48 0\n-244 13 0\n-244 45 0\n244 -13 -45 0\n-245 24 0\n-245 34 0\n245 -24 -34 0\n-246 -243 -244 -245 0\n-246 -243 244 245 0\n-246 243 -244 245 0\n-246 243 244 -245 0\n-247 6 0\n-247 49 0\n247 -6 -49 0\n-248 14 0\n-248 43 0\n248 -14 -43 0\n-249 22 0\n-249 35 0\n249 -22 -35 0\n-250 -247 -248 -249 0\n-250 -247 248 249 0\n-250 247 -248 249 0\n-250 247 248 -249 0\n-251 6 0\n-251 50 0\n251 -6 -50 0\n-252 14 0\n-252 44 0\n252 -14 -44 0\n-253 23 0\n-253 35 0\n253 -23 -35 0\n-254 -251 -252 -253 0\n-254 -251 252 253 0\n-254 251 -252 253 0\n-254 251 252 -253 0\n-255 6 0\n-255 51 0\n255 -6 -51 0\n-256 14 0\n-256 45 0\n256 -14 -45 0\n-257 24 0\n-257 35 0\n257 -24 -35 0\n-258 -255 -256 -257 0\n-258 -255 256 257 0\n-258 255 -256 257 0\n-258 255 256 -257 0\n-259 6 0\n-259 52 0\n259 -6 -52 0\n-260 15 0\n-260 43 0\n260 -15 -43 0\n-261 22 0\n-261 36 0\n261 -22 -36 0\n-262 -259 -260 -261 0\n-262 -259 260 261 0\n-262 259 -260 261 0\n-262 259 260 -261 0\n-263 6 0\n-263 53 0\n263 -6 -53 0\n-264 15 0\n-264 44 0\n264 -15 -44 0\n-265 23 0\n-265 36 0\n265 -23 -36 0\n-266 -263 -264 -265 0\n-266 -263 264 265 0\n-266 263 -264 265 0\n-266 263 264 -265 0\n-267 6 0\n-267 54 0\n267 -6 -54 0\n-268 15 0\n-268 45 0\n268 -15 -45 0\n-269 24 0\n-269 36 0\n269 -24 -36 0\n-270 -267 -268 -269 0\n-270 -267 268 269 0\n-270 267 -268 269 0\n-270 267 268 -269 0\n-271 7 0\n-271 46 0\n271 -7 -46 0\n-272 16 0\n-272 37 0\n272 -16 -37 0\n-273 25 0\n-273 28 0\n273 -25 -28 0\n-274 -271 -272 -273 0\n-274 -271 272 273 0\n-274 271 -272 273 0\n-274 271 272 -273 0\n-275 7 0\n-275 47 0\n275 -7 -47 0\n-276 16 0\n-276 38 0\n276 -16 -38 0\n-277 26 0\n-277 28 0\n277 -26 -28 0\n-278 -275 -276 -277 0\n-278 -275 276 277 0\n-278 275 -276 277 0\n-278 275 276 -277 0\n-279 7 0\n-279 48 0\n279 -7 -48 0\n-280 16 0\n-280 39 0\n280 -16 -39 0\n-281 27 0\n-281 28 0\n281 -27 -28 0\n-282 -279 -280 -281 0\n-282 -279 280 281 0\n-282 279 -280 281 0\n-282 279 280 -281 0\n-283 7 0\n-283 49 0\n283 -7 -49 0\n-284 17 0\n-284 37 0\n284 -17 -37 0\n-285 25 0\n-285 29 0\n285 -25 -29 0\n-286 -283 -284 -285 0\n-286 -283 284 285 0\n-286 283 -284 285 0\n-286 283 284 -285 0\n-287 7 0\n-287 50 0\n287 -7 -50 0\n-288 17 0\n-288 38 0\n288 -17 -38 0\n-289 26 0\n-289 29 0\n289 -26 -29 0\n-290 -287 -288 -289 0\n-290 -287 288 289 0\n-290 287 -288 289 0\n-290 287 288 -289 0\n-291 7 0\n-291 51 0\n291 -7 -51 0\n-292 17 0\n-292 39 0\n292 -17 -39 0\n-293 27 0\n-293 29 0\n293 -27 -29 0\n-294 -291 -292 -293 0\n-294 -291 292 293 0\n-294 291 -292 293 0\n-294 291 292 -293 0\n-295 7 0\n-295 52 0\n295 -7 -52 0\n-296 18 0\n-296 37 0\n296 -18 -37 0\n-297 25 0\n-297 30 0\n297 -25 -30 0\n-298 -295 -296 -297 0\n-298 -295 296 297 0\n-298 295 -296 297 0\n-298 295 296 -297 0\n-299 7 0\n-299 53 0\n299 -7 -53 0\n-300 18 0\n-300 38 0\n300 -18 -38 0\n-301 26 0\n-301 30 0\n301 -26 -30 0\n-302 -299 -300 -301 0\n-302 -299 300 301 0\n-302 299 -300 301 0\n-302 299 300 -301 0\n-303 7 0\n-303 54 0\n303 -7 -54 0\n-304 18 0\n-304 39 0\n304 -18 -39 0\n-305 27 0\n-305 30 0\n305 -27 -30 0\n-306 -303 -304 -305 0\n-306 -303 304 305 0\n-306 303 -304 305 0\n-306 303 304 -305 0\n-307 8 0\n-307 46 0\n307 -8 -46 0\n-308 16 0\n-308 40 0\n308 -16 -40 0\n-309 25 0\n-309 31 0\n309 -25 -31 0\n-310 -307 -308 -309 0\n-310 -307 308 309 0\n-310 307 -308 309 0\n-310 307 308 -309 0\n-311 8 0\n-311 47 0\n311 -8 -47 0\n-312 16 0\n-312 41 0\n312 -16 -41 0\n-313 26 0\n-313 31 0\n313 -26 -31 0\n-314 -311 -312 -313 0\n-314 -311 312 313 0\n-314 311 -312 313 0\n-314 311 312 -313 0\n-315 8 0\n-315 48 0\n315 -8 -48 0\n-316 16 0\n-316 42 0\n316 -16 -42 0\n-317 27 0\n-317 31 0\n317 -27 -31 0\n-318 -315 -316 -317 0\n-318 -315 316 317 0\n-318 315 -316 317 0\n-318 315 316 -317 0\n-319 8 0\n-319 49 0\n319 -8 -49 0\n-320 17 0\n-320 40 0\n320 -17 -40 0\n-321 25 0\n-321 32 0\n321 -25 -32 0\n-322 -319 -320 -321 0\n-322 -319 320 321 0\n-322 319 -320 321 0\n-322 319 320 -321 0\n-323 8 0\n-323 50 0\n323 -8 -50 0\n-324 17 0\n-324 41 0\n324 -17 -41 0\n-325 26 0\n-325 32 0\n325 -26 -32 0\n-326 -323 -324 -325 0\n-326 -323 324 325 0\n-326 323 -324 325 0\n-326 323 324 -325 0\n-327 8 0\n-327 51 0\n327 -8 -51 0\n-328 17 0\n-328 42 0\n328 -17 -42 0\n-329 27 0\n-329 32 0\n329 -27 -32 0\n-330 -327 -328 -329 0\n-330 -327 328 329 0\n-330 327 -328 329 0\n-330 327 328 -329 0\n-331 8 0\n-331 52 0\n331 -8 -52 0\n-332 18 0\n-332 40 0\n332 -18 -40 0\n-333 25 0\n-333 33 0\n333 -25 -33 0\n-334 -331 -332 -333 0\n-334 -331 332 333 0\n-334 331 -332 333 0\n-334 331 332 -333 0\n-335 8 0\n-335 53 0\n335 -8 -53 0\n-336 18 0\n-336 41 0\n336 -18 -41 0\n-337 26 0\n-337 33 0\n337 -26 -33 0\n-338 -335 -336 -337 0\n-338 -335 336 337 0\n-338 335 -336 337 0\n-338 335 336 -337 0\n-339 8 0\n-339 54 0\n339 -8 -54 0\n-340 18 0\n-340 42 0\n340 -18 -42 0\n-341 27 0\n-341 33 0\n341 -27 -33 0\n-342 -339 -340 -341 0\n-342 -339 340 341 0\n-342 339 -340 341 0\n-342 339 340 -341 0\n-343 9 0\n-343 46 0\n343 -9 -46 0\n-344 16 0\n-344 43 0\n344 -16 -43 0\n-345 25 0\n-345 34 0\n345 -25 -34 0\n-346 -343 -344 -345 0\n-346 -343 344 345 0\n-346 343 -344 345 0\n-346 343 344 -345 0\n-347 9 0\n-347 47 0\n347 -9 -47 0\n-348 16 0\n-348 44 0\n348 -16 -44 0\n-349 26 0\n-349 34 0\n349 -26 -34 0\n-350 -347 -348 -349 0\n-350 -347 348 349 0\n-350 347 -348 349 0\n-350 347 348 -349 0\n-351 9 0\n-351 48 0\n351 -9 -48 0\n-352 16 0\n-352 45 0\n352 -16 -45 0\n-353 27 0\n-353 34 0\n353 -27 -34 0\n-354 -351 -352 -353 0\n-354 -351 352 353 0\n-354 351 -352 353 0\n-354 351 352 -353 0\n-355 9 0\n-355 49 0\n355 -9 -49 0\n-356 17 0\n-356 43 0\n356 -17 -43 0\n-357 25 0\n-357 35 0\n357 -25 -35 0\n-358 -355 -356 -357 0\n-358 -355 356 357 0\n-358 355 -356 357 0\n-358 355 356 -357 0\n-359 9 0\n-359 50 0\n359 -9 -50 0\n-360 17 0\n-360 44 0\n360 -17 -44 0\n-361 26 0\n-361 35 0\n361 -26 -35 0\n-362 -359 -360 -361 0\n-362 -359 360 361 0\n-362 359 -360 361 0\n-362 359 360 -361 0\n-363 9 0\n-363 51 0\n363 -9 -51 0\n-364 17 0\n-364 45 0\n364 -17 -45 0\n-365 27 0\n-365 35 0\n365 -27 -35 0\n-366 -363 -364 -365 0\n-366 -363 364 365 0\n-366 363 -364 365 0\n-366 363 364 -365 0\n-367 9 0\n-367 52 0\n367 -9 -52 0\n-368 18 0\n-368 43 0\n368 -18 -43 0\n-369 25 0\n-369 36 0\n369 -25 -36 0\n-370 -367 -368 -369 0\n-370 -367 368 369 0\n-370 367 -368 369 0\n-370 367 368 -369 0\n-371 9 0\n-371 53 0\n371 -9 -53 0\n-372 18 0\n-372 44 0\n372 -18 -44 0\n-373 26 0\n-373 36 0\n373 -26 -36 0\n-374 -371 -372 -373 0\n-374 -371 372 373 0\n-374 371 -372 373 0\n-374 371 372 -373 0\n-375 9 0\n-375 54 0\n375 -9 -54 0\n-376 18 0\n-376 45 0\n376 -18 -45 0\n-377 27 0\n-377 36 0\n377 -27 -36 0\n-378 375 376 377 0\n-378 375 -376 -377 0\n-378 -375 376 -377 0\n-378 -375 -376 377 0\n58 0\n62 0\n66 0\n70 0\n74 0\n78 0\n82 0\n86 0\n90 0\n94 0\n98 0\n102 0\n106 0\n110 0\n114 0\n118 0\n122 0\n126 0\n130 0\n134 0\n138 0\n142 0\n146 0\n150 0\n154 0\n158 0\n162 0\n166 0\n170 0\n174 0\n178 0\n182 0\n186 0\n190 0\n194 0\n198 0\n202 0\n206 0\n210 0\n214 0\n218 0\n222 0\n226 0\n230 0\n234 0\n238 0\n242 0\n246 0\n250 0\n254 0\n258 0\n262 0\n266 0\n270 0\n274 0\n278 0\n282 0\n286 0\n290 0\n294 0\n298 0\n302 0\n306 0\n310 0\n314 0\n318 0\n322 0\n326 0\n330 0\n334 0\n338 0\n342 0\n346 0\n350 0\n354 0\n358 0\n362 0\n366 0\n370 0\n374 0\n378 0\n-1 2 3 4 5 6 7 8 9 10 11 12 13 -14 15 16 17 18 19 20 21 22 23 24 25 26 -27 28 29 30 31 32 33 34 35 -36 37 38 39 40 -41 42 43 44 45 -46 47 48 49 50 51 52 53 54 0\n-1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 -18 19 20 21 22 -23 24 25 26 27 28 29 30 31 -32 33 34 35 36 37 38 39 40 41 42 43 44 -45 -46 47 48 49 50 51 52 53 54 0\n1 2 3 4 -5 6 7 8 9 -10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 -27 28 29 30 31 32 33 34 35 -36 -37 38 39 40 41 42 43 44 45 46 47 48 49 -50 51 52 53 54 0\n1 2 3 4 5 6 7 8 -9 -10 11 12 13 14 15 16 17 18 19 20 21 22 -23 24 25 26 27 28 29 30 31 -32 33 34 35 36 -37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 -54 0\n1 2 3 4 -5 6 7 8 9 10 11 12 13 14 15 16 17 -18 -19 20 21 22 23 24 25 26 27 -28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 -45 46 47 48 49 -50 51 52 53 54 0\n1 2 3 4 5 6 7 8 -9 10 11 12 13 -14 15 16 17 18 -19 20 21 22 23 24 25 26 27 -28 29 30 31 32 33 34 35 36 37 38 39 40 -41 42 43 44 45 46 47 48 49 50 51 52 53 -54 0\n"
  "1140 d 23 36 49 54 65 66 71 73 75 77 88 92 93 97 100 101 103 104 127 140 147 153 166 205 218 244 250 251 255 257 258 270 281 283 296 309 319 322 328 332 335 348 361 367 370 371 372 374 375 376 378 380 381 383 384 385 387 388 389 393 400 401 434 439 478 491 498 503 504 507 556 586 587 591 593 594 595 597 598 601 602 604 605 606 608 609 610 612 614 615 619 620 621 624 647 686 718 721 722 723 725 726 727 734 736 738 740 751 790 821 825 828 829 831 832 837 841 842 845 851 853 855 857 868 907 920 944 945 946 959 972 985 1037 0\n1147 -40 -23 55 91 167 200 203 0 1054 1063 1082 1091 474 485 494 490 125 129 123 4 10 8 373 377 368 0\n1147 d 368 0\n1149 40 -14 -32 55 103 175 211 0 1054 1066 1084 1093 161 512 169 520 165 516 7 397 10 402 5 396 0\n1152 -164 -19 -40 56 91 199 0 1063 1090 355 356 6 121 130 126 476 480 474 0\n1152 d 474 0\n1153 22 -40 55 91 167 199 203 211 215 0 1090 1093 1094 475 514 519 513 524 530 527 480 1147 0\n1153 d 480 1147 0\n1154 14 -22 211 215 0 1093 1094 511 524 520 530 516 528 0\n1155 56 -22 -40 55 91 163 199 0 1054 1081 10 7 8 1152 360 364 0\n1156 -40 55 91 163 167 199 203 211 215 0 1054 1063 1081 1090 1153 1155 4 5 11 123 129 124 125 9 477 359 481 363 472 357 0\n1156 d 1153 0\n1157 -22 -10 95 201 213 215 0 1064 1094 516 477 528 138 530 142 525 136 0\n1158 -56 -9 46 47 48 49 50 51 52 53 -54 0 1055 1056 1057 1060 1062 1064 1065 1066 1067 1068 1071 1072 1073 1074 1080 1081 1082 1084 1085 1087 1088 1089 1090 1091 1093 1094 1095 1097 1098 1100 1103 1106 1107 1108 1111 1114 1116 1120 1121 1122 1125 4 5 15 132 249 366 483 600 2 119 236 353 470 704 28 145 262 41 158 392 509 743 860 171 405 522 639 873 886 535 184 80 431 782 444 561 678 1156 161 473 512 863 169 481 520 871 1157 358 397 436 363 402 441 357 396 435 485 407 524 537 641 446 459 693 576 680 563 494 416 530 546 650 455 689 572 527 528 646 451 685 568 412 490 165 867 542 86 112 463 788 814 697 346 229 580 931 47 749 138 151 241 709 90 466 792 700 583 51 753 142 155 246 714 84 458 786 692 575 45 747 136 149 240 708 108 342 225 810 927 186 173 888 875 115 349 232 817 934 195 182 897 884 107 341 224 809 926 191 178 893 880 33 267 20 254 38 272 25 259 32 266 19 253 369 603 377 611 373 607 1138 0\n1158 d 1157 1138 0\n1159 46 -9 47 48 49 50 51 52 53 -54 0 1054 1055 1056 1057 1060 1062 1063 1064 1066 1067 1069 1070 1071 1072 1075 1078 1080 1081 1082 1083 1084 1085 1086 1089 1091 1094 1095 1097 1098 1102 1103 1104 1107 1108 1109 1110 1116 1118 1121 1124 1125 2 119 236 353 470 704 15 132 366 483 28 379 730 41 158 275 392 509 626 171 405 522 639 873 652 535 418 80 197 314 210 561 912 1156 122 161 200 130 169 208 717 834 1158 10 7 8 204 165 126 216 229 567 580 918 931 879 541 528 177 138 489 840 220 571 922 883 545 530 181 142 493 844 525 524 175 136 487 838 214 565 916 877 539 43 277 17 30 238 355 706 719 732 82 108 342 225 316 459 693 576 810 927 52 286 26 39 247 364 715 728 741 91 232 325 583 934 48 282 22 35 243 360 711 724 737 87 224 321 575 926 398 411 424 632 645 658 111 345 813 463 697 402 415 428 636 649 662 115 349 817 466 700 396 409 422 630 643 656 107 341 809 458 692 369 382 377 390 373 386 1140 0\n1159 d 717 834 1158 1140 0\n1160 -19 -54 105 117 119 151 215 248 -343 0 1054 1057 1060 1062 1063 1067 1070 1071 1075 1078 1080 1084 1093 1094 1108 1116 1117 1124 1126 1129 1132 204 165 937 938 216 229 918 528 515 177 220 530 525 524 214 630 82 108 342 225 316 278 941 980 1019 232 325 947 224 321 943 118 170 1022 346 181 1025 349 175 1017 341 43 80 274 91 286 87 282 112 814 983 115 986 107 978 1 40 392 509 52 519 48 513 398 122 824 402 130 396 126 5 707 827 10 830 8 822 711 911 715 922 703 916 809 810 817 0\n1161 -14 -54 57 176 183 248 283 295 -343 0 1054 1062 1086 1111 1114 1126 396 630 5 746 785 941 10 793 947 1 943 107 789 112 115 109 422 428 424 754 750 0\n1161 d 754 750 0\n1162 22 -54 105 111 117 119 139 151 175 183 215 247 263 283 295 321 -343 348 352 0 1054 1062 1068 1072 1075 1078 1080 1084 1094 1102 1106 1126 397 631 402 636 1160 7 241 280 1161 285 524 530 527 528 867 943 947 940 941 955 968 279 681 343 186 689 195 685 191 346 320 111 349 324 341 318 235 108 246 115 240 107 4 1 10 0\n1162 d 1160 0\n1163 40 -54 95 103 111 115 119 139 151 175 183 187 203 211 215 219 223 227 247 263 283 295 319 -343 348 352 0 1054 1062 1064 1066 1069 1070 1081 1087 1089 1090 1091 1093 1094 1095 1096 1097 1098 1120 161 200 473 512 551 863 169 208 520 559 871 1162 1154 516 555 541 528 216 567 580 545 530 220 571 539 525 214 565 577 108 433 459 583 442 575 438 469 112 463 481 115 466 477 107 458 138 489 1 352 142 493 136 487 4 355 10 364 8 360 0\n1163 d 1162 0\n1164 217 -22 -32 -54 55 95 187 203 215 223 227 0 1054 1064 1081 1087 1089 1090 1091 1094 1096 1097 1098 530 529 525 488 566 493 571 487 565 355 472 433 459 550 576 442 559 438 555 463 580 466 583 458 575 352 469 364 481 360 477 8 138 10 142 4 136 0\n1165 55 -14 -22 -32 -40 -54 95 115 167 187 203 215 223 227 0 1069 1071 1087 1089 1093 1094 1096 1097 1098 513 516 517 1164 527 531 526 564 572 568 203 229 554 580 207 558 201 552 225 433 459 576 232 442 583 224 438 575 118 463 469 466 1156 458 352 0\n1165 d 1164 0\n1166 33 -22 -40 -87 115 187 223 0 1062 1069 1087 1096 203 554 207 558 201 552 108 433 115 442 112 438 0\n1167 12 -32 -33 -40 -87 103 111 115 0 1062 1066 1068 1069 108 199 115 208 111 204 191 163 195 168 186 162 0\n1168 -89 -11 -12 -19 67 75 79 -87 0 1057 1059 1060 1062 111 112 87 91 83 45 51 47 114 110 70 74 78 0\n1168 d 114 74 78 0\n1169 -14 -40 -54 67 75 79 95 103 111 115 167 175 187 203 211 215 223 227 0 1057 1060 1062 1066 1068 1069 1086 1093 1095 513 519 514 515 1165 1 107 68 535 418 1166 1167 201 207 202 165 169 160 1168 115 109 422 428 423 424 542 48 546 52 538 44 188 84 194 90 189 86 113 0\n1169 d 1165 1166 1167 1168 0\n1170 348 -9 48 49 50 51 52 53 -54 349 352 0 1062 1069 1071 1088 1089 1094 1095 1096 1097 1098 1127 210 444 561 678 80 197 314 431 548 782 535 418 184 67 522 41 158 275 392 509 626 743 860 960 952 132 366 483 1159 939 1163 1169 524 537 1154 530 546 553 527 528 542 558 462 579 552 446 459 576 563 455 466 583 572 451 458 575 568 112 352 469 203 229 207 201 108 225 115 232 107 224 1 118 1156 0\n1170 d 960 952 1159 1163 1169 0\n1171 14 -16 -44 -54 55 103 143 215 251 304 321 329 0 1054 1066 1076 1094 1103 1108 1116 524 641 530 650 527 528 646 893 867 294 813 709 298 817 292 809 160 703 169 714 165 708 7 5 10 0\n1172 55 -16 -44 -54 103 143 175 211 215 251 304 321 329 340 357 361 365 0 1054 1066 1067 1076 1094 1103 1108 1116 1118 1120 1125 1127 1130 955 1171 643 649 645 1010 997 984 930 813 839 956 709 934 817 961 926 809 950 859 833 703 870 844 714 838 708 174 525 5 530 10 528 7 1149 165 864 169 992 160 999 292 991 298 171 293 182 178 0\n1172 d 1171 0\n1173 -14 -44 -87 149 183 251 257 0 1062 1086 1103 643 649 645 659 308 423 111 428 115 422 109 0\n1174 -348 -54 103 111 143 147 175 183 211 215 251 255 279 319 327 352 357 360 361 365 372 0 1055 1056 1062 1067 1068 1076 1077 1094 1103 1104 1120 1121 1122 1125 1127 1128 1130 1134 954 999 994 1033 862 888 875 810 927 1044 871 897 953 968 304 655 312 663 1172 1 107 1173 524 641 530 650 527 528 646 893 294 1047 969 930 298 1050 973 934 292 1041 965 926 186 173 991 28 872 195 171 884 191 182 880 33 111 178 956 38 115 20 961 109 951 32 16 17 24 0\n1174 d 953 1172 1173 0\n1175 -217 -26 -34 -54 269 323 360 364 0 1100 1107 1121 527 528 607 880 884 875 1007 994 694 603 700 611 692 599 0\n1176 352 -9 49 52 -54 353 357 360 361 364 365 372 373 0 1054 1062 1064 1070 1071 1072 1073 1074 1080 1094 1102 1103 1104 1128 1130 1131 1133 973 1038 1030 999 1012 158 392 509 626 860 965 210 991 1004 262 730 288 522 639 873 886 652 418 301 184 1174 1170 956 997 1036 632 645 658 697 346 636 649 662 957 1175 530 525 524 656 643 630 265 343 252 239 273 349 269 341 111 228 235 248 247 260 243 256 7 137 215 220 214 108 225 115 232 107 224 1 131 10 142 4 136 0\n1176 d 1174 1170 957 1175 0\n1177 -257 -16 -54 215 219 340 361 365 0 1054 1062 1064 1066 1067 1071 1076 1077 1094 1095 1097 1103 1108 1116 1118 1120 1122 1125 1127 1129 1130 1131 1133 1134 657 658 1010 997 1047 930 891 813 839 956 1034 934 926 885 859 833 896 844 838 135 174 525 564 530 527 528 646 542 546 538 890 929 862 1005 979 992 810 1031 1044 871 1012 999 817 1038 1050 867 809 1041 709 982 703 1030 1004 991 986 714 561 301 171 288 639 978 708 572 182 650 158 5 568 178 642 229 137 293 955 141 298 961 292 951 160 303 133 169 312 222 165 308 233 7 111 227 10 108 1 115 107 0\n1178 353 -9 49 52 -54 357 360 361 364 365 372 373 376 0 1054 1062 1066 1068 1077 1078 1081 1089 1094 1095 1103 1104 1106 1108 1116 1120 1122 1126 1130 1131 1133 158 509 860 314 999 1012 1038 991 1004 1030 522 639 886 652 535 301 184 678 1176 966 967 1007 1046 862 888 810 927 871 897 1177 662 656 524 537 641 1154 530 546 650 358 527 528 542 646 893 867 462 307 813 709 943 311 817 305 809 160 186 703 169 195 714 165 191 708 7 111 5 356 10 362 1 2 354 107 939 456 115 947 467 108 109 941 461 318 680 324 689 320 685 0\n1178 d 1176 1177 0\n1179 -217 -9 -27 -34 -54 269 323 327 360 364 0 1100 1107 1122 527 528 607 893 897 888 1007 994 694 603 700 611 692 599 0\n1180 49 52 357 360 361 364 365 372 373 376 377 0 1054 1062 1064 1070 1071 1072 1073 1074 1080 1094 1102 1103 1104 1130 1131 1133 1134 626 1050 1038 1012 999 1041 1042 991 1004 1030 522 639 873 886 652 210 1178 969 1049 1010 697 346 632 645 658 636 649 662 970 1179 530 525 524 630 656 643 239 343 349 341 235 248 261 247 243 7 265 252 273 260 269 111 228 256 137 215 220 214 108 225 115 232 107 224 1 131 10 142 4 136 0\n1180 d 1178 970 1179 265 252 273 260 269 256 0\n1181 -216 -17 -43 -54 268 323 361 373 0 1102 1107 1121 525 524 877 630 883 878 997 1036 632 697 636 700 625 692 0\n1182 -356 -54 151 191 215 227 251 259 263 323 360 361 364 373 0 1054 1062 1066 1071 1072 1078 1080 1088 1089 1094 1097 1098 1100 1105 1106 1107 979 980 994 1007 603 681 343 694 689 1181 530 527 528 685 697 671 346 320 700 675 349 324 692 669 341 318 599 446 459 576 563 235 108 225 611 455 572 607 451 568 242 112 463 229 580 246 115 466 232 583 240 107 458 224 575 4 1 352 365 118 157 469 482 508 10 1156 7 161 165 169 0\n1182 d 1181 0\n1183 357 52 360 361 364 365 372 373 376 377 0 1129 1130 1133 1134 1038 314 665 999 1050 1041 1042 991 1030 522 639 873 444 561 678 1180 978 986 1182 0\n1183 d 1180 1182 0\n1184 -217 -25 -35 -54 251 341 360 372 0 1103 1120 1125 527 528 646 867 650 642 994 1033 862 927 871 934 859 926 0\n1185 360 52 361 364 365 372 373 376 377 0 1054 1062 1064 1067 1070 1071 1076 1094 1108 1114 1116 1118 1120 1121 1123 1124 1125 1130 1133 1134 999 1050 1038 782 899 1041 1042 1030 991 210 912 171 288 522 639 873 1183 982 983 1010 997 930 813 839 878 917 883 922 1184 530 525 877 916 862 784 810 901 927 793 817 910 934 789 809 906 926 112 703 216 229 859 833 220 871 844 214 867 838 108 225 177 706 115 232 181 715 107 224 175 711 1 131 290 8 10 299 4 295 136 137 142 0\n1185 d 1183 1184 0\n1186 -35 -17 -54 217 257 327 340 361 365 0 1094 1098 1121 1122 1125 1010 997 659 930 891 878 579 934 896 926 890 872 577 883 583 877 575 525 521 530 0\n1187 27 -9 -17 -50 -54 183 -231 291 304 327 352 0 1054 1058 1083 1086 1098 1111 1112 1113 1116 1122 1128 969 891 813 774 973 896 817 779 965 890 809 773 379 577 742 755 382 421 390 583 429 579 425 386 60 749 762 8 753 766 747 760 5 57 10 63 1 55 0\n1188 -231 -9 -17 -44 -50 -54 115 119 145 155 160 183 244 263 268 291 304 327 352 377 0 1054 1058 1069 1070 1073 1076 1079 1080 1098 1106 1187 1049 684 346 333 688 349 337 682 341 331 576 248 287 199 212 583 298 208 221 580 292 217 204 56 59 254 7 63 259 55 253 1 4 10 0\n1188 d 1187 0\n1189 217 -9 -17 -44 -50 -54 115 119 155 160 183 244 257 263 268 291 304 327 340 352 361 365 373 377 0 1094 1103 1107 1121 1125 1186 294 645 1188 575 521 530 525 524 877 643 649 638 692 700 697 1049 1036 930 878 934 883 926 872 0\n1189 d 1186 1188 0\n1190 27 -9 -17 -32 -50 -54 111 183 219 291 304 327 340 352 0 1054 1062 1066 1068 1071 1089 1095 1098 1111 1113 1116 1120 1122 1125 930 891 813 774 934 896 817 779 926 890 809 773 859 187 226 538 577 742 109 460 195 546 191 542 111 228 462 579 115 232 466 583 107 224 458 575 1 118 157 352 365 469 482 508 521 1156 161 863 169 871 165 867 7 748 10 753 5 747 0\n1191 361 52 364 365 372 373 376 377 0 1054 1062 1065 1066 1068 1071 1076 1079 1080 1088 1097 1104 1106 1122 1130 1131 1133 1134 1038 197 1012 1050 1041 1042 1030 1004 210 327 444 561 678 886 769 652 535 418 184 1185 992 993 1000 1007 1033 990 343 616 655 694 967 810 927 663 1189 527 528 1190 1049 1010 893 684 346 333 294 897 688 349 337 889 682 341 331 446 563 287 108 225 455 572 298 451 568 292 112 229 160 186 115 232 195 107 224 191 1 144 157 150 155 169 149 165 4 7 10 0\n1191 d 1185 1189 1190 0\n1192 32 -17 215 323 0 1094 1121 879 528 883 530 877 525 0\n1193 -17 -35 -54 147 255 269 292 328 341 364 0 1062 1071 1077 1089 1094 1098 1103 1104 1107 1125 1007 773 890 304 655 694 109 460 226 577 928 312 663 700 934 308 659 692 926 111 228 462 579 638 872 115 232 466 583 107 224 458 575 1 118 157 352 365 391 469 482 508 521 1156 1192 1149 524 641 530 650 527 646 0\n1194 -340 -9 -35 -50 -54 111 147 161 353 368 372 376 0 1054 1058 1065 1068 1075 1076 1077 1080 1128 927 928 1046 1033 1020 304 343 967 291 278 312 349 973 308 341 965 150 189 274 287 145 194 286 299 155 188 282 295 149 56 7 59 4 63 10 55 1 0\n1196 -89 -26 -35 147 299 376 0 1077 1115 111 112 308 802 312 806 304 797 1046 0\n1197 -18 -35 -54 89 147 161 183 217 255 340 368 372 376 0 1054 1062 1064 1070 1071 1075 1076 1077 1080 1094 1098 1104 1046 1033 1020 929 304 343 655 291 278 226 577 312 349 663 308 341 659 228 274 287 579 232 286 299 583 224 282 295 575 131 209 7 137 215 521 142 220 530 525 214 136 108 4 115 10 107 1 0\n1198 42 -35 -54 89 109 120 125 161 177 184 197 217 233 0 1054 1062 1067 1071 1075 1080 1084 1089 1094 1098 226 577 232 583 224 575 170 521 181 530 525 524 175 214 422 277 108 342 460 115 349 466 107 341 458 1 274 391 286 402 282 396 7 5 10 0\n1199 364 52 365 368 372 373 376 377 0 1054 1058 1065 1067 1068 1070 1075 1077 1086 1093 1094 1095 1112 1113 1115 1116 1121 1122 1124 1125 1130 1131 1133 1134 1012 1050 1038 1041 1042 1030 1004 210 795 912 886 769 652 535 418 301 184 1191 995 996 1036 1010 697 346 969 930 891 813 774 896 779 1196 1193 758 992 875 1001 990 1194 934 926 872 884 880 541 528 515 190 177 545 194 1197 797 810 914 806 817 923 802 809 919 463 755 216 229 580 767 220 763 60 398 424 428 1198 539 188 511 524 56 303 277 173 518 530 63 312 180 521 55 308 172 510 1 150 144 275 155 286 149 282 4 7 10 0\n1199 d 1191 1196 1193 1194 1197 1198 0\n1200 27 -54 -328 340 0 1122 1125 930 891 934 896 926 885 0\n1201 -33 -9 -54 -100 125 152 -284 333 357 0 1065 1071 1111 1129 906 230 748 150 753 155 743 144 978 224 986 232 980 225 318 0\n1202 -12 -45 120 145 156 161 217 0 1076 1080 1094 214 344 331 525 350 291 530 339 297 522 289 0\n1203 125 -9 -45 -54 -100 119 145 149 152 156 161 217 -284 -328 333 340 357 0 1065 1068 1070 1071 1077 1080 1122 1125 1201 216 931 220 934 1202 926 342 225 885 349 232 896 341 224 892 300 144 183 311 155 305 150 186 191 195 0\n1203 d 1201 0\n1204 -56 -9 -17 -42 -45 -54 89 119 145 149 152 156 161 217 304 333 340 357 0 1111 1116 4 5 890 149 747 1203 228 229 113 906 814 748 817 753 809 742 0\n1204 d 1203 0\n1205 -33 -9 -17 -19 115 152 333 357 0 1069 1120 1129 906 204 865 208 199 200 318 864 980 870 986 860 978 0\n1206 217 -9 -17 -42 -45 -54 55 89 115 119 145 149 152 156 161 304 333 340 357 0 1054 1066 1070 1071 1077 1080 1122 1125 890 1204 10 7 1205 216 229 931 220 934 926 885 896 892 165 1202 342 225 349 232 341 224 300 157 311 169 305 160 0\n1206 d 1204 1205 1202 0\n1207 12 -32 -42 -45 -54 55 125 149 161 0 1054 1065 1066 1068 1071 1077 1080 342 225 349 232 341 224 300 144 157 183 311 305 160 186 169 195 165 191 7 150 10 155 4 149 0\n1208 55 -9 -17 -42 -45 -51 -54 89 115 119 145 149 152 156 161 304 333 340 357 0 1054 1066 1069 1111 1120 1122 1125 1129 890 1200 1206 528 893 894 887 924 859 936 932 203 229 207 1207 318 201 980 161 863 986 871 978 867 158 743 748 169 753 165 747 7 5 10 0\n1208 d 1206 1207 0\n1209 89 -9 -17 -42 -45 -51 -54 115 119 145 149 152 156 161 304 333 340 357 361 0 1062 1069 1120 1126 1129 1130 1208 1 2 107 939 115 108 331 318 993 941 980 999 947 986 991 943 978 522 873 906 860 1192 203 867 207 871 201 863 0\n1209 d 1208 0\n1210 -12 -9 -17 152 156 285 345 349 357 361 0 1054 1066 1108 1111 1120 1126 1129 1130 318 941 980 947 986 939 978 2 704 158 743 860 753 747 5 707 10 715 7 8 711 865 870 864 161 169 165 331 993 999 991 522 873 1192 0\n1210 d 331 0\n1211 -42 -9 -17 -45 -51 -54 79 115 119 151 155 297 301 304 333 340 365 377 0 1054 1057 1060 1062 1077 1078 1079 1080 1108 1111 1116 890 1200 1010 1049 294 307 983 996 346 333 320 324 337 1209 112 789 802 815 709 748 943 956 819 807 1210 82 108 342 91 117 349 87 105 341 7 46 300 311 305 43 50 42 743 753 747 5 707 10 713 2 705 0\n1211 d 1200 337 1209 1210 0\n1212 -55 -9 -17 -32 -54 57 69 88 93 112 297 357 0 1054 1057 1062 1063 1068 1126 1129 1 2 13 107 939 115 111 112 191 789 195 943 183 947 120 941 128 981 121 987 6 977 44 42 50 0\n1213 -49 -9 -10 -37 55 69 129 141 357 0 1057 1072 1075 1129 978 986 980 240 246 235 236 3 40 51 45 276 277 284 0\n1213 d 236 276 277 284 0\n1214 357 -9 -17 -32 -54 57 69 88 93 112 124 129 141 297 333 0 1054 1063 1071 1111 1120 1212 10 4 5 747 1213 743 860 753 748 867 906 871 229 863 232 123 224 129 118 0\n1214 d 1212 1213 0\n1215 19 -9 -17 -32 -54 88 112 124 297 333 340 0 1054 1062 1063 1071 1120 1125 7 46 124 241 280 1214 982 867 789 906 112 229 931 115 232 934 107 224 926 1 118 859 10 129 871 4 863 123 0\n1216 -32 -9 -17 -45 -54 88 112 117 124 153 160 297 333 340 0 1066 1068 1071 1077 1080 1215 165 204 321 229 346 232 349 224 341 157 183 300 169 195 160 191 305 306 311 0\n1216 d 1215 0\n1217 32 -17 -51 220 328 0 1095 1122 892 541 895 544 887 536 872 521 1192 0\n1218 -357 -9 -17 -32 -45 -54 112 115 124 297 304 333 340 365 369 0 1069 1113 1116 1120 1125 982 983 867 789 906 1023 1010 814 203 931 320 774 817 207 934 809 926 768 859 779 871 773 863 109 201 1216 342 0\n1219 33 -12 -54 -105 115 124 0 1066 1069 1071 203 229 207 232 201 224 161 157 169 0\n1220 -19 -9 -12 -17 -32 -51 -54 115 124 151 328 333 357 377 0 1069 1078 1120 1125 1129 165 227 928 1219 906 204 865 208 200 864 870 860 859 978 926 986 934 980 930 318 1049 324 320 0\n1220 d 1219 0\n1221 -12 -9 -17 -32 -51 -54 79 115 124 151 328 333 357 377 0 1054 1057 1060 1069 1120 1126 1129 1220 7 46 85 202 90 207 84 201 5 44 863 10 50 1 2 42 939 860 977 871 987 867 981 943 941 947 0\n1221 d 1220 0\n1222 365 368 369 372 373 376 377 0 1069 1078 1114 1115 1123 1131 1132 1133 1134 1038 1025 1050 1041 1042 1030 1017 210 327 795 80 197 314 782 899 1199 1005 1006 1013 1046 1003 784 797 810 901 927 793 806 910 1211 187 226 538 889 1217 1218 1221 108 199 342 316 208 325 1216 0\n1222 d 1199 1211 1217 1218 1221 1216 0\n1225 19 -9 -17 -32 -54 88 124 139 297 333 345 357 0 1054 1057 1075 1126 1129 7 46 124 241 280 285 1214 186 279 941 980 947 986 939 978 2 41 10 51 5 45 0\n1225 d 1214 279 0\n1226 -17 -9 -32 -54 88 117 124 139 297 321 332 333 345 357 0 1066 1071 1120 1125 1225 165 204 229 931 232 224 157 169 161 903 864 927 870 934 859 926 0\n1226 d 1225 0\n1227 -19 -32 -54 117 124 332 -339 0 1066 1071 1125 165 204 229 931 232 934 224 927 157 903 169 161 0\n1228 -18 -9 57 296 345 368 0 1054 1126 1020 786 941 5 947 10 939 2 0\n1229 14 -35 215 251 0 1094 1103 524 641 530 527 650 646 0\n1229 d 650 646 0\n1230 40 -8 -14 -32 103 175 211 309 0 1117 824 1149 830 2 822 0\n1231 357 -9 -32 -35 -54 88 117 124 139 223 260 295 -329 331 335 368 0 1093 1096 1102 1114 1121 1122 1123 1124 1125 1129 984 787 826 865 904 943 792 909 1226 888 979 875 897 986 885 978 926 158 392 509 626 1227 7 1228 914 927 923 934 931 919 878 882 874 522 639 1229 1230 513 519 514 633 555 637 559 629 550 669 0\n1231 d 1226 1227 0\n1232 18 -25 -40 -54 57 88 93 124 295 331 0 1054 1062 1063 1071 1114 1123 784 901 910 906 229 232 224 118 129 123 4 10 1 107 115 112 793 789 0\n1232 d 793 789 0\n1233 -40 -25 -35 -54 57 88 93 124 147 295 331 376 0 1054 1062 1063 1071 1077 1232 1046 304 312 308 111 228 115 232 107 224 1 118 10 129 4 123 0\n1233 d 1232 0\n1234 19 -25 -35 -54 88 124 147 295 -321 331 376 0 1054 1062 1065 1066 1077 1120 1123 1125 7 124 163 1233 161 863 902 167 871 910 860 859 906 159 926 931 144 934 927 928 1046 304 312 308 111 150 115 155 107 149 1 4 10 0\n1234 d 312 308 0\n1235 12 -9 -32 -35 -54 79 115 161 223 260 295 -329 331 335 368 376 0 1060 1062 1066 1069 1071 1075 1080 1089 1098 82 108 199 342 225 91 208 349 341 274 300 1231 982 867 1234 282 165 87 204 286 112 229 580 278 115 232 669 107 224 459 576 1 118 157 583 169 575 161 469 482 508 521 463 466 458 352 365 1156 0\n1235 d 1231 1234 463 0\n1236 -117 -9 -35 -54 140 161 331 356 376 0 1075 1080 1123 1129 202 203 282 286 274 275 341 978 349 986 343 982 1046 906 901 910 0\n1237 -19 -9 -32 -35 -54 104 117 140 161 320 356 376 0 1075 1080 1120 1125 1129 282 204 286 931 274 275 341 978 349 986 343 982 1046 867 927 871 934 859 926 0\n1238 -32 -9 -27 -35 -54 79 115 152 161 223 260 295 331 335 368 376 0 1054 1057 1060 1069 1120 1126 893 1235 318 278 941 980 1236 207 201 161 863 1237 7 46 85 90 84 5 44 10 50 1 2 42 939 860 947 871 943 867 0\n1238 d 1235 1236 1237 0\n1239 -356 32 -54 233 260 341 368 0 1098 1125 979 980 1020 669 927 576 934 583 926 575 872 521 1192 0\n1240 40 -25 32 -54 57 69 103 260 331 -357 368 0 1054 1057 1064 1065 1067 1070 1076 1080 1093 1094 1095 1123 1129 512 902 983 541 528 515 177 518 910 906 216 580 931 1239 988 977 159 510 131 144 170 209 521 534 181 220 530 545 525 524 175 214 539 43 290 342 148 50 156 42 1 10 4 136 142 137 138 295 152 299 345 287 349 341 0\n1240 d 1239 0\n1241 -40 -25 -35 -54 57 93 116 161 295 331 376 0 1080 201 108 342 225 349 341 300 1233 0\n1241 d 201 1233 0\n1242 -25 32 -35 -54 57 69 93 116 161 260 295 331 368 376 0 1066 984 164 1241 161 167 1240 0\n1242 d 1241 1240 0\n1244 -55 -9 -35 -54 140 152 161 345 0 1060 1062 1063 1071 1072 1075 1080 1087 1098 1102 1105 1107 1126 1 2 107 939 947 941 318 82 108 342 225 115 349 111 112 341 347 235 274 697 671 286 282 85 124 241 89 246 81 240 431 665 121 675 128 669 120 433 693 576 222 442 700 234 438 692 230 631 625 638 580 636 583 630 575 1229 521 0\n1245 49 -9 -54 57 69 80 113 141 152 161 217 221 285 345 -365 0 1054 1057 1064 1068 1072 1075 1076 1080 1084 1094 1095 1102 1111 1131 41 275 392 626 743 1009 282 51 753 241 285 1244 10 4 5 45 747 84 186 290 1005 342 193 1014 349 1003 341 185 235 287 131 246 299 240 295 629 137 637 142 633 136 397 525 402 530 396 521 537 536 544 0\n1245 d 285 1244 0\n1246 19 -9 32 -54 79 115 152 161 260 295 331 -365 368 376 0 1054 1057 1060 1062 1063 1067 1069 1071 1072 1080 1094 1098 1129 7 46 85 124 241 1009 541 528 190 177 90 202 280 207 1242 748 943 982 1245 978 986 980 318 669 108 342 225 576 349 341 235 246 240 4 121 10 128 1 2 107 42 120 115 50 170 222 111 43 181 234 230 175 580 525 583 530 575 521 0\n1246 d 202 280 207 1242 1245 0\n1247 12 -19 -54 109 115 -141 161 217 260 0 1054 1060 1062 1063 1064 1066 1067 1069 1071 1075 1076 1078 1080 1093 1094 1095 1098 1102 1107 1110 1116 1118 1124 1125 1132 1134 82 108 199 342 225 316 208 349 204 341 229 580 918 931 274 287 313 232 286 325 224 278 321 118 131 157 170 669 1048 1035 1022 697 181 693 576 700 583 692 575 625 508 521 534 530 525 524 175 630 160 290 636 169 299 632 165 295 541 515 137 545 519 142 539 513 136 928 122 4 934 130 926 126 911 833 840 922 844 916 838 810 1018 1031 1044 732 1025 1222 1050 1008 1041 1017 80 91 87 112 814 115 817 107 809 1 729 10 741 8 737 0\n1248 368 369 372 373 376 377 0 1070 1075 1078 1080 1093 1094 1096 1098 1105 1123 1129 1132 1133 1134 1050 1038 1041 1042 1030 210 912 1025 1017 80 197 314 548 665 782 899 1222 1009 1008 1049 671 346 320 675 324 1238 528 515 177 1246 282 1247 318 278 980 286 274 275 341 978 349 986 343 982 1046 901 910 906 216 554 580 220 558 214 525 530 521 575 510 583 518 576 512 552 0\n1248 d 1025 1222 1238 1246 1247 0\n1249 -36 -9 -18 265 335 360 373 0 1094 1124 1130 685 1036 527 917 995 922 999 916 991 525 522 530 0\n1252 -215 -9 -54 232 257 360 0 1098 1130 521 522 575 991 583 999 579 996 659 0\n1253 -33 -18 -43 215 224 229 247 335 360 0 1094 1096 1102 1124 1130 568 527 530 525 524 916 630 922 636 917 631 632 555 997 559 1001 547 990 523 0\n1254 369 372 373 376 377 0 1054 1060 1072 1078 1080 1082 1087 1088 1094 1097 1100 1104 1105 1106 1107 1115 1124 1132 1133 1134 1038 1050 1041 1042 1030 444 561 678 795 912 1248 1018 1026 1033 1046 1016 603 681 993 343 655 694 689 1019 1249 697 671 346 320 700 349 692 341 625 651 664 235 313 663 675 669 433 446 550 576 563 455 1252 572 599 611 324 1253 918 922 916 525 530 527 451 607 86 437 801 242 440 805 246 432 799 240 365 369 4 377 373 8 10 1 81 89 82 318 0\n1254 d 1248 1019 1249 675 599 324 1253 318 0\n1255 -217 -25 27 -36 -54 263 372 0 1096 1098 1106 1120 1122 1123 1125 527 528 930 891 685 867 689 680 681 1033 901 927 934 926 885 898 859 896 910 871 906 862 863 554 580 890 552 577 558 583 547 575 0\n1256 -41 -54 120 125 155 305 313 336 341 -369 0 1054 1055 1058 1060 1061 1063 1064 1066 1067 1071 1079 1081 1084 1087 1091 1094 1097 1099 1102 1108 1116 1118 1123 1125 1131 1132 1134 214 916 1021 1022 82 95 225 329 810 901 927 1018 1031 1044 232 338 817 934 1027 224 334 809 926 1015 1016 118 131 157 170 20 59 98 137 176 703 742 781 898 872 833 1043 102 142 181 910 844 1052 136 175 906 838 1049 4 17 121 56 160 567 706 1008 24 130 63 169 715 711 8 359 10 1 2 94 81 55 16 939 561 678 89 522 483 571 1255 85 86 530 565 165 126 524 433 1192 489 1005 493 1012 487 1004 355 589 418 362 354 391 430 442 438 397 592 631 402 596 588 625 636 1161 0\n1256 d 1161 0\n1257 33 -9 -54 119 155 217 305 313 325 329 336 361 -369 0 1070 1094 1098 1121 1122 1130 216 229 580 931 220 1256 525 876 530 882 521 522 575 991 874 583 999 885 577 992 896 890 0\n1257 d 1256 0\n1258 18 -54 -333 341 0 1123 1125 901 927 910 934 898 926 0\n1259 372 373 376 377 0 1094 1124 1130 1133 1134 1038 1050 1041 1042 1030 210 327 678 912 1254 1021 1022 1036 1049 839 878 917 995 930 891 813 922 1255 1257 906 1258 1033 916 993 525 999 530 991 522 0\n1259 d 1254 1255 1257 1258 0\n1260 26 -9 -18 -44 -54 217 219 341 360 0 1094 1095 1103 1124 1125 1130 917 995 999 991 522 639 530 525 524 916 643 922 649 911 644 926 529 934 541 928 545 539 0\n1261 360 -9 -18 -33 -44 -54 217 219 257 268 341 373 0 1094 1097 1098 1103 1106 1107 1260 1036 697 684 700 692 638 677 688 682 576 563 1252 530 524 643 649 644 645 568 659 572 579 560 583 575 0\n1261 d 1260 1252 0\n1262 215 -9 -17 27 -44 -54 111 183 217 219 291 323 327 352 0 1094 1095 1097 1103 1107 1122 530 1192 891 896 525 524 529 890 643 566 644 538 649 546 638 639 542 692 523 696 560 700 571 693 565 0\n1263 341 -9 -18 -33 -44 -54 217 256 268 352 364 373 0 1054 1058 1083 1086 1098 1104 1111 1112 1113 1116 1122 1125 1128 1131 932 1008 969 891 813 774 1012 1004 886 769 652 535 418 184 896 779 663 973 1261 992 890 773 577 928 382 421 811 934 429 817 926 809 872 742 755 965 379 390 1262 521 522 575 583 579 425 386 60 749 762 8 753 766 747 760 5 57 10 63 1 55 0\n1263 d 973 1261 965 1262 0\n1264 -215 -9 -44 -53 -54 143 155 160 217 228 232 244 251 257 263 268 352 364 377 0 1054 1058 1067 1069 1076 1086 1093 1097 1098 1103 1111 1120 1130 1131 521 522 575 562 991 583 570 579 580 566 659 529 294 645 996 1009 866 515 177 298 649 999 1012 292 643 992 1004 56 173 420 511 418 180 518 429 172 510 425 196 743 860 60 749 753 870 63 747 864 55 5 200 1 208 10 204 7 0\n1265 -33 -9 -18 -44 -53 -54 160 217 244 256 268 352 364 373 377 0 1080 1094 1097 1098 1103 1104 1106 1107 1263 930 1049 697 684 346 700 349 692 341 638 651 677 326 663 688 682 576 563 287 1264 530 524 643 649 644 645 568 659 572 579 560 583 575 0\n1265 d 1263 287 1264 0\n1266 32 -17 215 -220 0 1095 1192 541 873 545 523 534 0\n1267 23 -41 -53 215 -252 0 1097 1103 1106 566 644 683 649 638 639 679 523 687 560 680 571 565 0\n1268 215 -18 -44 -53 -54 217 337 341 0 1094 1095 1122 1124 1125 530 525 524 916 643 922 911 926 934 928 539 1267 529 892 541 1266 545 888 535 895 887 0\n1268 d 1267 0\n1269 32 -5 -42 220 -323 0 1095 1121 1122 892 879 541 882 544 875 536 890 886 896 0\n1270 217 -9 -18 -44 -53 -54 160 244 256 268 352 364 373 377 0 1094 1097 1098 1103 1106 1125 1265 567 580 918 931 1268 521 522 533 575 562 583 570 576 577 564 682 929 526 935 537 641 924 874 1269 529 644 683 648 688 640 677 0\n1270 d 1265 1268 0\n1271 220 -9 -14 -32 -54 -231 256 268 -339 364 377 0 1095 1098 1104 1107 1125 1131 539 577 928 583 934 579 930 542 1049 546 697 535 700 1004 692 1012 651 1009 663 659 0\n1272 -51 -8 -9 -32 -328 364 0 1122 1131 1004 887 1012 894 1008 893 0\n1273 -8 -9 -14 -17 -32 -54 -231 -252 256 268 364 377 0 1103 1107 1122 1131 926 1271 538 890 1272 886 1003 896 1014 891 1049 1010 697 645 700 649 692 638 0\n1273 d 1271 1272 0\n1274 -17 -9 -14 -32 -41 -44 -54 -231 256 268 -359 364 373 377 0 1103 1107 1124 1130 1134 994 643 1043 1053 998 1259 1031 916 1273 911 922 917 1036 997 697 645 700 649 692 638 0\n1274 d 1273 0\n1275 -215 -9 -44 -54 -217 256 268 364 373 377 0 1094 1098 1104 1106 1107 1130 521 522 532 528 575 991 525 524 1274 992 999 995 996 1036 697 684 700 692 651 677 663 688 659 682 579 576 583 0\n1275 d 1274 0\n1276 50 -9 -14 -18 -32 -44 -53 -54 108 120 160 324 336 0 1067 1070 1093 1102 1120 1121 1123 1124 1126 1129 1130 171 873 990 182 884 178 880 215 917 995 219 921 1000 211 913 994 157 898 859 862 979 871 867 904 943 982 909 986 903 978 512 392 509 626 520 1149 516 2 631 939 636 947 630 941 0\n1277 -14 -9 -18 -23 -32 -44 -53 -54 160 215 216 0 1054 1062 1066 1067 1068 1070 1073 1080 1097 1113 1121 1122 1123 1124 1125 1130 1131 1134 526 1043 174 213 564 876 915 1276 991 523 560 572 568 216 905 918 931 219 921 211 913 157 170 183 885 924 898 872 182 935 909 884 178 929 903 880 254 187 889 161 995 195 897 169 999 191 893 165 992 111 345 1047 1008 774 7 349 1053 341 1046 248 1006 259 1012 253 1004 4 769 10 779 1 773 107 109 115 0\n1277 d 1276 0\n1278 340 -9 -17 -18 -32 -50 -54 111 183 219 291 327 352 0 1054 1062 1066 1068 1071 1089 1095 1098 1111 1113 1116 1120 1122 1125 929 187 226 538 577 889 195 546 897 191 542 893 111 228 462 579 930 813 774 232 583 934 779 224 575 926 773 118 157 469 482 508 521 859 109 460 811 115 466 817 107 458 809 1 352 365 742 1156 161 863 169 871 165 867 7 748 10 753 5 747 0\n1280 50 14 -360 0 1130 522 639 990 1229 1000 996 0\n1281 -17 -9 14 -18 -23 -32 -44 -54 160 215 268 352 364 377 0 1054 1062 1085 1086 1088 1089 1095 1098 1107 1110 1111 1113 1116 1122 1131 994 407 420 537 1280 523 534 573 546 542 423 462 579 696 427 584 700 692 638 1229 1009 1012 1004 886 769 184 1278 928 578 890 446 459 896 466 891 458 404 443 416 455 412 451 749 775 112 814 779 773 109 733 811 115 817 107 809 1 729 742 741 753 737 747 8 5 10 0\n1281 d 1280 1278 0\n1282 35 -9 -32 -44 -53 -54 160 356 360 364 0 1054 1055 1066 1067 1068 1073 1076 1080 1120 1121 1126 1127 1129 1130 1131 294 983 996 1009 994 999 1012 862 875 991 1004 171 288 873 184 884 880 956 986 298 978 158 860 871 867 943 292 160 186 173 169 195 182 165 191 178 7 345 254 20 349 341 248 259 253 4 17 10 24 1 2 16 939 951 947 961 940 955 0\n1282 d 986 298 978 292 20 349 341 0\n1283 373 376 377 0 1094 1095 1107 1133 1134 1050 1041 1042 1259 1031 1032 1039 1046 1029 343 616 655 694 967 1006 1270 527 528 1275 531 1277 537 1281 979 992 1282 1229 638 639 692 523 700 534 696 546 542 0\n1283 d 1259 1270 1275 1277 1281 1282 0\n1284 14 -32 -50 -54 -251 -325 341 365 0 1094 1095 1098 1103 1104 1107 1121 1125 1131 524 537 641 654 638 648 692 644 529 532 523 534 573 546 542 579 657 696 584 661 700 653 693 694 1003 578 1013 928 1007 934 875 926 884 872 0\n1285 -340 -14 -35 219 255 376 0 1095 1104 927 928 1046 539 655 545 663 540 659 0\n1286 364 -9 -14 27 -32 -35 -50 -54 -325 376 0 1062 1068 1071 1089 1098 1104 1113 1121 1122 1125 1131 1008 930 891 774 1012 1004 886 769 652 535 184 896 779 1285 934 926 872 884 875 1007 890 773 655 187 226 577 109 460 663 195 659 191 462 579 111 228 466 583 115 232 458 575 107 224 352 365 391 469 482 508 521 1 118 157 1156 1149 0\n1286 d 1285 0\n1287 -251 -9 27 -32 -35 -54 -325 360 376 0 1094 1095 1103 1104 1121 1122 1125 1131 638 639 1008 930 891 1284 1286 1005 1006 1013 994 1046 656 1003 642 927 653 648 934 660 644 926 659 529 885 872 540 896 884 890 876 538 526 544 531 536 521 0\n1287 d 1284 1286 0\n1288 -14 -9 27 -32 -35 -41 -50 -54 217 220 255 -325 376 0 1062 1068 1071 1086 1089 1093 1094 1095 1097 1104 1105 1130 1131 526 539 991 878 1047 1008 529 533 187 226 997 1283 566 523 998 1035 508 534 560 1287 546 571 640 542 565 664 423 462 657 459 667 662 466 676 656 458 672 1006 391 417 514 1012 428 519 1004 422 513 184 109 195 191 111 228 115 232 107 224 1 157 1149 0\n1289 340 -9 27 -32 -35 -50 -54 -325 360 376 0 1098 1104 1106 1121 1122 1125 1047 930 891 1283 934 1035 926 885 872 896 884 876 875 890 994 538 577 681 1287 640 651 677 689 685 527 1288 654 1229 663 521 659 575 579 583 0\n1289 d 1287 1288 0\n1290 -32 -9 -26 27 -35 -50 -54 376 0 1054 1058 1085 1087 1088 1089 1094 1095 1098 1102 1104 1107 1109 1112 1116 1122 1130 1131 880 991 997 1008 891 813 998 1289 927 928 1046 655 694 1006 1012 1004 886 652 535 896 663 890 659 758 462 540 579 696 545 700 539 692 407 524 628 625 638 637 1229 633 521 532 436 575 529 583 410 449 576 414 406 430 443 456 441 454 467 435 448 461 5 57 720 811 817 809 716 755 728 767 724 763 8 60 10 63 1 55 0\n1290 d 1289 0\n1291 14 -9 32 -35 -50 -54 -215 293 317 329 341 360 365 0 1054 1058 1068 1085 1087 1088 1093 1095 1098 1102 1104 1109 1112 1115 1116 1122 1125 1130 407 511 537 628 654 991 541 515 190 1010 521 518 544 999 813 575 510 536 995 626 886 652 184 637 896 663 194 633 659 436 579 583 576 577 890 1269 188 758 874 56 924 935 929 797 810 817 809 716 755 794 767 806 763 802 60 411 450 63 414 55 406 1 430 443 441 454 435 448 5 720 10 728 8 724 0\n1292 -215 -9 32 -35 -54 293 317 329 341 365 -373 0 1094 1097 1098 1121 1124 1125 1130 1133 521 522 879 528 1034 575 991 533 997 998 1291 526 564 876 915 882 874 924 911 935 923 919 567 580 570 583 562 577 1029 929 1040 1031 0\n1292 d 998 1291 0\n1293 256 -14 -26 -35 -41 42 -54 109 147 183 217 233 255 288 305 0 1054 1062 1084 1085 1086 1089 1104 1109 1112 1115 1116 663 659 423 462 428 422 109 460 811 466 817 458 809 391 404 716 755 794 767 763 398 411 402 415 396 409 5 720 798 728 806 724 802 8 112 10 115 1 107 0\n1294 -50 -9 27 -35 -54 -373 376 0 1054 1058 1067 1071 1082 1084 1085 1088 1094 1095 1097 1098 1104 1106 1107 1112 1115 1116 1125 1131 1133 1034 1035 1008 930 891 852 813 774 1290 541 528 177 1292 523 530 534 560 573 525 524 545 539 226 577 928 585 934 926 872 1192 758 1005 1012 1004 652 418 301 1293 655 662 1046 657 797 810 1031 698 581 817 1040 229 567 809 1029 232 571 755 794 224 565 767 806 170 446 693 680 763 802 181 702 60 398 411 450 175 690 453 56 679 445 63 687 365 391 404 55 683 402 415 1 396 409 5 369 10 377 8 373 0\n1294 d 1290 1292 1293 0\n1295 -35 -9 27 -54 -373 376 0 1094 1103 1121 1130 1034 997 1294 522 639 873 990 1229 1001 992 993 1192 643 880 649 884 644 876 529 526 531 0\n1295 d 1294 0\n1296 50 -9 -14 -17 -54 249 253 305 357 -373 0 1054 1061 1084 1085 1086 1088 1094 1103 1109 1112 1115 1116 1121 1133 405 522 639 756 873 1034 649 643 1032 1040 1029 1192 880 884 876 526 531 529 410 449 415 409 96 447 720 759 798 453 767 445 763 391 417 398 424 402 428 396 422 5 811 817 809 716 794 728 806 724 802 8 99 10 102 1 94 0\n1296 d 1192 0\n1297 323 -14 -17 -32 -50 215 -267 -325 329 0 1094 1095 1097 1107 1121 1122 884 874 523 876 885 534 560 526 896 531 890 529 538 566 546 571 542 565 696 693 700 0\n1298 -32 -9 -14 -17 -26 -50 -54 215 -267 329 341 376 0 1104 1122 1125 1134 880 893 1043 690 1052 1283 1295 658 1297 872 926 934 927 928 1046 890 655 896 661 886 653 0\n1298 d 1297 0\n1299 -17 -9 -14 -54 215 249 253 305 329 341 357 361 -373 376 0 1094 1103 1121 1125 1130 1296 1034 991 999 993 643 649 638 692 1298 879 528 1266 530 539 525 928 877 934 883 926 872 0\n1299 d 1298 0\n1300 17 -9 -14 -26 -54 249 305 357 361 365 0 1054 1061 1084 1085 1086 1088 1103 1104 1109 1112 1115 1116 1130 1131 1133 1134 758 1005 992 1043 997 1012 999 645 658 1004 991 652 418 405 639 756 662 649 767 656 643 763 1045 1032 398 411 424 1052 415 428 1283 409 422 1040 96 447 720 798 811 1029 817 809 716 794 728 724 8 806 802 99 450 102 453 94 445 1 391 10 402 5 396 0\n1300 d 806 0\n1301 8 -6 -14 -17 -26 -215 -231 257 329 376 0 1094 1095 1098 1104 1122 1124 885 911 896 890 538 577 583 579 580 919 923 914 915 1046 526 655 533 661 528 653 542 535 546 0\n1302 -14 -9 -54 249 253 257 305 329 341 357 361 365 -373 376 0 1103 1104 1122 1125 1130 1034 1300 1296 991 999 993 643 649 638 1299 521 575 1301 926 934 927 928 1046 890 655 896 661 886 653 0\n1302 d 1300 1296 1299 1301 0\n1303 -328 -9 27 -54 376 0 1122 1125 1131 1008 930 891 896 885 886 926 1004 934 1012 927 1006 1046 0\n1304 -51 -9 -26 -54 220 293 305 327 328 341 365 376 0 1094 1095 1098 1104 1106 1107 1122 1124 1131 1134 887 1004 1043 897 911 1012 1052 1005 1006 1283 890 1046 1035 577 914 1049 923 1295 919 632 645 658 983 996 580 1302 583 524 654 575 661 521 534 653 530 546 677 690 527 528 685 542 689 696 680 701 695 0\n1305 215 -9 14 -17 27 -36 -54 111 183 219 268 291 327 340 352 0 1054 1062 1066 1068 1071 1087 1089 1094 1095 1098 1106 1107 1113 1122 891 774 524 537 546 779 896 530 773 890 527 528 109 460 187 226 577 685 542 195 462 579 696 191 466 583 700 111 228 458 575 692 115 232 352 365 430 469 482 508 677 107 224 1154 689 1 118 157 436 680 1156 441 435 161 5 169 10 165 7 0\n1306 -17 -9 14 27 -36 -54 111 183 219 291 328 364 0 1098 1103 1107 1122 1007 890 1047 891 641 895 694 967 1045 577 928 1283 1295 645 648 1305 521 522 575 640 583 690 579 702 698 0\n1306 d 1305 0\n1307 376 377 0 1094 1121 1122 1130 1131 1134 1283 1034 1035 1049 1008 930 891 813 1050 1042 1041 774 1295 632 645 658 983 996 1303 895 1302 524 537 1304 1003 769 535 418 184 1013 1306 992 875 999 991 522 873 530 884 528 880 0\n1307 d 1283 1050 774 1295 1303 1302 1304 1306 0\n1309 304 -18 -54 57 89 297 305 0 1054 1062 1114 1116 812 817 109 809 115 781 107 792 1 786 10 5 0\n1310 21 -18 -32 -54 104 124 271 279 297 305 0 1054 1056 1066 1071 1116 33 111 228 232 224 157 169 165 7 1309 811 818 807 731 705 28 2 38 10 32 4 0\n1310 d 1309 0\n1311 340 -18 -23 -32 -54 107 272 279 305 320 337 341 0 1067 1068 1070 1071 1097 1108 1120 1123 1124 1125 929 934 187 226 926 911 898 859 922 871 916 867 174 213 564 709 787 904 182 713 909 178 903 215 161 219 1310 191 195 183 224 211 232 561 229 572 568 0\n1312 50 -18 -23 -32 -45 -54 220 272 279 305 308 312 315 320 324 327 341 371 0 1054 1065 1066 1068 1077 1091 1092 1095 1108 1117 1118 1120 1121 1125 171 522 639 873 884 880 839 917 843 1311 928 935 539 924 1229 887 848 307 535 301 184 145 496 311 546 305 542 160 186 501 195 506 191 500 150 485 155 149 4 835 483 494 490 827 830 822 2 704 10 715 7 8 165 711 169 865 158 869 861 0\n1312 d 843 1311 835 0\n1313 -340 -23 -46 203 208 308 341 0 1091 1117 1125 928 935 500 924 485 822 494 830 490 827 0\n1313 d 827 0\n1314 -46 -18 -23 -32 -54 203 208 272 279 305 308 320 324 341 0 1063 1068 1091 1108 1120 1121 1123 1124 1125 1313 929 934 187 226 926 911 898 872 859 884 871 880 867 917 709 787 904 922 713 909 916 903 486 122 161 494 1310 490 191 125 195 128 183 120 0\n1314 d 1313 0\n1315 340 -18 -23 -32 -54 227 272 279 305 320 324 341 0 1068 1071 1097 1108 1120 1121 1123 1124 1125 929 934 187 226 926 911 898 872 859 884 871 880 867 917 709 787 904 922 713 909 916 903 564 161 572 1310 568 191 229 195 232 183 224 0\n1316 14 -18 -45 -54 215 320 324 327 329 351 371 0 1054 1065 1085 1089 1091 1092 1094 1095 1098 1109 1110 1112 1119 1121 1125 1128 1131 1134 407 524 537 1046 530 527 528 893 1047 1008 969 930 852 813 735 1053 974 1043 968 1002 706 732 823 849 1013 739 856 1007 758 719 836 1312 523 482 534 560 573 546 542 462 501 579 584 495 506 1314 2 1315 928 935 578 500 924 459 485 848 874 466 494 145 882 458 490 878 404 151 416 155 412 149 762 4 765 10 757 8 716 724 728 0\n1316 d 719 836 1312 495 1314 1315 0\n1317 -8 -14 -18 55 -220 -256 320 327 357 367 0 1093 1095 1102 1104 1120 1132 887 652 535 662 545 658 541 984 826 865 1021 869 1026 861 1020 158 392 509 626 629 1230 637 513 633 519 514 0\n1318 55 -14 215 288 320 327 329 -340 357 365 367 377 0 1054 1069 1084 1093 1094 1095 1102 1104 1105 1112 1124 1125 1132 1307 927 928 1045 539 656 1317 924 911 935 931 930 1049 1010 893 1022 671 632 658 541 528 515 1026 662 545 530 1020 651 534 525 629 668 523 916 635 674 756 922 627 666 767 917 392 509 197 763 519 398 513 402 200 396 208 5 204 10 7 0\n1318 d 1317 0\n1319 32 -1 -18 215 -220 288 327 0 1059 1067 1068 1071 1077 1080 1094 1095 1103 1124 1130 1131 1133 541 528 190 177 1266 537 545 530 1005 992 534 535 525 523 887 68 916 171 639 990 911 922 181 1001 917 918 175 997 69 303 186 307 645 1009 76 310 193 649 1012 72 302 185 643 1004 230 339 222 1032 1028 234 1040 225 1036 1048 346 1307 350 1045 344 0\n1320 -340 -14 215 288 320 327 329 351 357 365 367 377 0 1104 1117 1125 1128 927 928 1307 539 1045 656 1318 1 2 1319 893 969 930 974 935 968 924 823 887 822 652 830 662 826 658 984 0\n1320 d 1318 0\n1321 -32 -18 -45 -54 215 320 324 327 329 340 351 371 0 1067 1068 1070 1071 1094 1097 1108 1110 1120 1121 1123 1124 1125 1128 893 929 969 930 813 735 187 226 974 934 968 926 706 732 911 898 872 859 739 884 871 880 867 917 709 787 904 922 713 909 916 903 174 213 525 564 161 530 527 1310 191 195 183 224 232 229 568 572 560 561 523 211 171 219 182 215 178 0\n1321 d 1310 0\n1322 8 -14 -18 -45 -54 111 213 219 292 -336 340 351 361 0 1054 1059 1067 1069 1071 1074 1077 1093 1104 1122 1124 1125 1131 1134 885 924 911 915 1046 656 929 936 922 226 889 917 918 897 997 932 307 658 1009 1047 662 1053 652 1043 536 185 1002 1028 508 521 170 196 222 1013 519 234 1007 513 230 862 875 200 72 267 1321 208 177 204 181 7 175 69 303 76 310 68 302 1 261 10 272 4 266 0\n1323 327 -54 215 288 292 320 324 328 357 361 365 377 0 1068 1094 1095 1104 1122 1125 1134 897 1307 1053 1044 1045 1043 963 1015 1028 1316 656 1320 929 187 538 1321 541 528 515 190 544 530 193 525 916 1322 926 887 934 652 930 662 1010 658 0\n1323 d 1316 1320 1321 1322 0\n1324 -14 -32 -41 -45 -54 215 257 263 269 0 1094 1097 1104 1107 656 526 662 531 651 529 679 692 566 561 700 571 693 565 0\n1325 -336 -8 -32 -33 -45 -51 -54 149 155 215 240 257 263 269 351 0 1054 1061 1082 1085 1086 1088 1094 1097 1104 1106 1107 1113 1114 1115 1121 1131 1134 914 915 1046 1324 407 420 524 654 530 661 527 653 568 638 690 1229 701 1009 695 446 680 563 689 572 685 560 561 1048 523 1053 405 873 1043 416 1002 412 1013 424 775 1007 427 771 875 419 778 884 365 443 770 880 455 781 794 800 451 805 99 788 799 792 96 369 786 102 377 5 94 373 1 8 10 0\n1325 d 1324 0\n1326 -33 -8 -18 -32 -45 -51 -54 149 155 215 240 257 263 269 324 351 0 1094 1097 1121 1124 1325 916 525 564 530 527 568 572 560 561 523 913 873 921 884 917 880 0\n1326 d 1325 0\n1327 -26 -23 -32 -45 -54 125 143 149 161 215 251 324 -340 341 349 351 0 1054 1062 1066 1068 1071 1074 1077 1080 1121 880 884 873 289 261 339 350 344 108 225 232 224 157 183 958 268 272 266 4 300 311 305 160 186 169 195 165 191 7 111 10 115 1 107 0\n1327 d 958 300 0\n1328 41 -8 -18 -32 -45 -51 -54 125 143 149 161 215 251 292 337 341 349 351 0 1054 1062 1082 1085 1086 1088 1094 1113 1114 1115 1116 1121 1124 1125 525 876 915 926 934 530 921 527 913 444 795 1327 800 878 805 882 799 874 369 408 447 405 455 416 451 412 112 788 814 424 775 778 770 781 807 792 818 786 812 5 109 421 115 427 107 419 1 365 10 377 8 373 0\n1328 d 1327 0\n1329 215 -54 288 292 320 324 328 357 361 365 377 0 1054 1061 1076 1079 1082 1085 1086 1088 1094 1095 1098 1103 1104 1106 1107 1113 1114 1115 1122 1124 1127 1133 1134 1307 1053 1044 1045 1043 950 963 1028 1323 885 886 895 892 891 1049 1010 1035 697 346 294 307 645 658 1039 1033 291 330 603 642 681 297 648 684 687 333 954 336 962 1326 229 580 918 931 1328 916 922 912 679 651 690 662 701 656 695 407 420 524 537 446 576 530 583 527 575 534 546 542 423 427 419 365 404 443 416 455 412 451 775 99 788 801 778 770 781 794 792 805 786 799 5 96 369 102 377 94 373 1 8 10 0\n1329 d 1323 684 333 954 336 962 1326 1328 0\n1330 -8 -50 -256 324 328 361 371 377 0 1103 1104 1121 1122 1133 874 1307 882 1044 878 997 645 658 662 651 652 640 887 648 895 642 891 1033 1049 1039 1035 0\n1331 -216 -32 -50 324 328 361 371 377 0 1121 1124 525 524 1307 1044 1045 916 656 1330 911 872 922 884 917 880 0\n1332 8 -5 -18 -32 -50 -54 229 288 320 324 328 0 1054 1058 1066 1067 1070 1097 1098 1112 1114 1115 1120 1121 1122 1123 1124 1125 885 924 911 898 872 859 575 897 884 871 893 880 867 930 761 800 917 787 904 935 765 922 909 929 757 916 903 577 781 794 174 213 564 161 583 792 805 570 580 786 799 562 5 57 210 221 217 59 176 63 180 55 172 1 157 10 169 7 165 0\n1333 -15 -26 -45 264 267 371 0 1107 1133 682 695 1032 701 1040 697 1036 0\n1334 -32 -54 -215 288 320 324 328 361 377 0 1054 1058 1085 1086 1089 1094 1095 1097 1098 1103 1106 1109 1113 1114 1115 1121 1131 1134 521 522 1307 1053 575 1044 1045 1043 1002 1028 1331 532 529 410 566 644 683 1332 874 882 878 997 1009 1013 1007 771 1330 656 407 420 537 641 414 648 406 640 417 456 677 690 429 688 1333 459 576 563 468 583 570 579 562 542 425 464 795 546 60 775 788 801 535 778 805 770 799 716 781 57 720 792 63 728 786 55 724 5 1 8 10 0\n1334 d 1331 1332 1330 1333 0\n1336 7 -26 -50 57 72 135 159 288 377 0 1054 1058 1062 1074 1080 1112 1114 1116 755 781 807 1307 767 1044 1045 763 60 63 55 1 105 10 4 5 266 786 272 792 267 788 113 117 108 109 344 812 350 818 346 813 1049 0\n1337 -29 -18 185 -231 293 339 0 1098 1125 425 776 579 930 583 935 577 929 0\n1338 14 -5 -26 -50 145 149 213 221 -231 288 292 339 351 377 0 1054 1056 1058 1060 1076 1077 1080 1086 1095 1109 1112 1113 1115 420 537 1307 544 1044 1045 536 769 418 301 780 429 311 305 56 290 297 289 261 339 1337 60 762 63 765 55 757 1 27 79 716 794 1336 7 8 11 724 728 720 799 805 801 87 91 82 83 344 6 350 30 345 39 35 0\n1338 d 1337 1336 0\n1339 -26 -5 -50 213 216 221 -231 288 292 335 339 351 361 377 0 1095 1104 1124 1125 997 1307 294 307 658 1044 1045 1338 656 526 662 915 652 923 536 919 544 931 538 935 929 0\n1339 d 1338 0\n1341 42 -19 -45 115 120 123 145 156 217 -231 0 1066 1069 1071 1076 1080 1094 1097 1098 1121 1122 1124 1133 226 577 889 573 574 224 234 583 157 580 230 204 345 208 199 200 344 214 350 525 564 876 915 339 530 522 289 297 290 291 162 168 164 529 566 570 562 912 1029 923 919 878 1034 882 1039 874 1033 885 1044 897 1307 893 1047 0\n1342 -57 61 115 120 123 156 217 -231 339 377 0 1069 1076 1080 1094 1125 1133 1134 7 8 574 1307 1053 22 1044 1045 1043 293 1028 1341 929 935 931 930 204 1049 208 1035 346 199 1039 344 214 1033 350 525 291 339 530 297 522 289 0\n1342 d 1341 0\n1343 1 -50 60 115 120 123 144 156 217 -231 295 303 339 357 377 0 1054 1055 1062 1074 1076 1080 1114 1116 1 14 1307 26 1044 1045 105 1342 10 4 5 266 786 792 787 788 984 294 297 289 261 339 272 267 113 117 108 109 344 812 350 818 346 813 1049 0\n1343 d 105 1342 0\n1344 17 -54 377 0 1058 1067 1070 1094 1098 1112 1115 1121 1124 1125 1129 1130 1131 1133 1134 758 771 862 1005 888 979 992 875 1307 1053 1044 1043 963 976 989 1002 1028 988 1001 1014 1329 521 522 575 1334 879 541 528 515 177 882 533 874 924 911 1339 761 800 917 1034 765 922 1039 757 916 1033 781 794 807 174 213 291 330 805 180 799 172 18 57 209 222 221 196 1343 55 63 59 217 580 931 583 935 577 929 0\n1344 d 1329 1334 1339 196 1343 0\n1346 42 -27 -231 339 0 1098 1125 577 928 583 936 580 932 0\n1347 232 -32 -35 40 -42 -54 -231 248 269 0 1090 1093 1098 1102 1104 1107 583 578 473 512 573 579 693 659 700 692 625 651 637 663 633 654 475 514 479 518 471 510 2 158 392 1149 0\n1348 339 -17 -18 -27 -35 -45 -54 -231 236 248 259 269 321 0 1054 1069 1090 1096 1107 1114 1120 1122 1123 1125 926 573 885 898 859 870 864 200 473 551 902 910 1346 929 890 935 896 931 892 906 787 1347 576 695 701 690 666 197 548 782 208 559 792 204 555 786 7 475 5 10 479 2 471 0\n1348 d 1346 1347 0\n1350 -139 -8 -18 151 321 333 0 1120 1123 274 275 315 861 899 869 909 863 903 0\n1351 -52 -5 -35 -45 248 259 269 0 1096 1102 1107 666 549 625 690 637 701 633 695 553 550 557 0\n1352 -231 -17 -18 -27 -35 -45 140 151 236 248 259 269 297 309 321 333 0 1054 1075 1114 1117 1123 573 574 1351 782 899 792 909 786 903 5 824 830 1348 924 1350 822 286 2 282 10 7 0\n1352 d 1348 0\n1354 8 -17 -18 -27 215 227 325 0 1094 1097 1121 1122 1125 885 924 872 883 877 525 564 530 572 527 528 568 893 931 897 935 889 929 0\n1356 -55 -8 -18 -45 81 127 161 309 333 0 1060 1080 1117 1123 1 2 822 237 830 339 824 350 903 344 909 82 899 89 81 0\n1357 -54 377 0 1054 1072 1075 1078 1093 1102 1105 1111 1114 1120 1129 1130 1131 1132 1133 1134 1307 1044 1045 1344 1007 1053 1043 976 989 1002 1015 1028 1013 1009 1008 1049 1022 697 671 346 320 1026 1020 239 278 317 590 629 668 980 323 674 988 984 748 787 826 865 904 1352 575 508 521 560 1035 1039 1033 993 1001 997 878 1354 1350 286 282 7 85 241 245 1356 10 5 747 786 753 792 743 782 861 666 869 625 638 863 637 1229 513 633 519 514 0\n1357 d 1344 1053 1352 1035 993 1001 997 1354 1350 1356 0\n1359 27 -8 -18 339 -364 0 1122 1125 1131 1008 930 891 1013 935 1003 929 887 889 895 0\n1360 5 -18 -212 224 -256 259 -332 339 0 1093 1095 1096 1104 1123 1125 508 534 547 519 559 514 515 555 905 931 909 935 899 929 666 538 651 546 662 542 657 0\n1361 -52 -5 224 233 -256 259 0 1096 1104 549 666 557 651 554 662 581 657 0\n1362 -364 -8 -35 -212 -256 -332 377 0 1096 1098 1102 1104 1105 1107 1123 1129 1132 1006 901 1357 574 691 925 1359 1049 1022 697 671 701 695 550 576 667 585 674 1360 1361 548 899 1016 559 909 1026 904 905 1020 984 555 581 629 980 988 631 657 635 977 662 627 651 0\n1362 d 1359 1361 0\n1364 36 -5 -45 -52 231 -256 267 0 1096 1098 1104 1105 1107 549 697 671 701 695 550 576 667 557 585 674 554 666 581 651 657 662 0\n1365 32 -8 -212 320 0 1093 1120 866 515 869 519 861 509 0\n1366 27 -8 -18 -32 -256 328 339 0 1095 1104 1122 1125 930 891 935 895 929 887 538 652 535 662 546 657 542 0\n1367 -35 -8 -40 -212 -256 377 0 1096 1098 1102 1104 1105 1107 1123 1129 1132 655 1307 1357 1044 574 691 925 903 1362 1007 862 888 979 1365 1366 1049 1022 697 671 701 695 550 576 667 585 674 1360 1364 548 899 1016 559 909 1026 904 905 1020 984 581 555 629 988 657 631 635 977 662 627 651 0\n1367 d 1362 1365 1366 1360 0\n1368 -27 -6 -32 -33 249 -321 -327 367 377 0 1102 1120 1122 1125 1132 1049 932 893 1307 1357 1022 894 1044 925 1026 936 1020 928 629 890 635 862 627 871 860 0\n1369 -32 -6 -8 -25 -33 249 -256 -327 367 377 0 1122 1125 867 1307 1357 1044 925 1368 930 891 935 895 929 889 0\n1369 d 1368 0\n1370 52 -6 -8 -212 249 -256 -327 -332 377 0 1094 1121 1122 1123 899 1016 511 909 904 905 1369 892 879 528 895 888 889 539 1266 522 533 874 526 882 876 0\n1370 d 1369 0\n1371 36 -45 -259 267 0 1105 1107 697 671 701 674 695 667 0\n1372 -40 -8 -14 377 0 1104 1122 1125 513 1307 1357 1044 1045 691 925 903 656 1367 632 658 662 651 652 887 1370 666 1371 1049 930 891 935 895 929 889 0\n1372 d 1367 1370 1371 0\n1373 27 -8 -14 -18 -45 55 303 320 339 0 1054 1083 1089 1098 1104 1114 1116 1119 1122 1123 1125 1047 930 891 852 813 926 935 656 1372 818 457 574 929 902 812 577 850 889 382 460 585 856 895 468 848 887 379 652 390 662 657 581 464 386 905 788 8 908 10 900 5 782 786 792 0\n1374 51 -27 -256 364 0 1104 1131 1003 652 1014 662 1010 658 0\n1375 -257 -8 -14 -18 -32 -45 -51 55 104 197 233 303 332 369 0 1054 1066 1078 1093 1095 1102 1104 1114 1123 1125 1132 657 658 656 903 581 464 542 660 512 905 931 788 653 908 625 900 314 782 1016 792 1026 786 1020 5 317 629 10 325 637 7 633 165 321 514 169 1048 518 158 1357 510 925 534 935 546 929 538 0\n1376 -30 -6 -14 -32 40 55 81 189 248 0 1054 1084 1102 87 7 10 5 396 438 397 631 402 635 392 627 0\n1376 d 438 0\n1377 364 -8 -14 -18 -27 40 -45 55 80 188 197 233 259 303 369 0 1054 1057 1060 1066 1087 1104 1108 1110 1113 1114 1116 1120 1122 1132 1007 656 161 863 902 771 888 1374 887 895 892 1375 662 651 666 80 431 782 1016 91 442 1026 1020 629 1376 788 814 792 818 786 812 5 44 707 733 10 7 8 165 737 169 741 158 729 861 770 869 778 865 775 711 48 715 52 704 40 3 0\n1378 -32 -8 -14 -18 -27 40 -45 -51 55 80 188 197 233 259 303 369 0 1054 1060 1066 1087 1102 1104 1114 1120 1129 1131 1132 161 863 902 656 1377 1375 662 651 666 80 431 782 1016 91 1026 1020 629 442 980 1376 788 792 786 5 10 7 165 169 158 861 627 869 635 865 632 984 1010 988 1011 976 1004 0\n1378 d 1375 442 980 1376 0\n1379 -51 -8 -14 -18 -27 40 -45 55 80 188 197 233 259 303 369 0 1094 1121 1122 887 1377 1005 1378 892 879 528 895 889 539 1266 522 533 874 526 882 876 0\n1379 d 1378 1266 0\n1380 -14 -8 55 377 0 1054 1075 1080 1089 1095 1098 1104 1105 1107 1114 1120 1123 1125 1131 1132 1307 1357 1044 1045 340 457 574 691 808 925 656 1372 863 902 1373 1049 1022 697 671 346 701 350 695 344 433 459 576 667 82 468 585 674 1377 1379 1003 652 535 1013 662 1009 657 581 464 905 931 788 908 935 900 929 782 1016 538 792 1026 546 786 1020 542 5 278 866 10 869 7 861 282 275 286 0\n1380 d 1372 1373 1377 1379 0\n1381 32 -8 216 220 377 0 1094 1095 1097 1104 1107 1121 1124 1125 1131 879 541 528 1307 1357 544 530 1044 1045 691 925 521 522 536 874 1003 652 882 1269 876 875 928 916 526 1007 936 654 1013 663 1009 1008 659 932 696 567 918 701 922 695 912 563 562 570 0\n1382 40 -8 -18 -27 -32 -51 55 64 100 112 280 297 333 0 1054 1056 1063 1065 1066 1110 1114 1123 122 161 902 908 900 782 792 786 5 10 7 8 165 737 169 741 157 730 146 154 150 151 35 126 39 130 27 119 3 0\n1383 30 -8 -18 -27 -32 -51 55 100 112 115 188 223 303 333 0 1087 1116 1123 437 788 814 440 818 812 31 733 1382 903 909 899 432 549 198 352 365 469 482 508 521 118 1156 0\n1383 d 1156 0\n1384 42 -8 -18 -27 -32 55 116 184 188 192 197 216 224 303 339 0 1069 1086 1088 1094 1095 1096 1122 1125 148 187 538 928 889 893 936 897 932 886 203 554 905 206 557 1383 464 423 540 427 544 419 536 443 521 455 530 451 527 0\n1384 d 1383 0\n1385 5 -33 216 228 0 1094 1097 521 560 530 572 527 568 0\n1386 -27 -8 55 377 0 1054 1063 1069 1071 1072 1074 1080 1089 1093 1095 1096 1098 1105 1107 1114 1120 1122 1125 1131 1132 1049 1307 1357 1380 1022 697 671 346 1044 1045 223 340 457 574 691 808 925 420 511 524 537 628 701 350 1381 695 344 893 433 446 459 550 576 667 563 199 225 468 585 674 234 1384 929 935 931 581 230 1385 540 267 544 536 886 1003 897 888 1007 1013 1009 1351 197 548 782 1016 208 559 1026 204 555 1020 7 124 241 514 239 10 245 518 4 5 510 266 786 860 272 792 261 787 237 867 119 871 129 863 123 0\n1386 d 1384 0\n1387 55 -8 377 0 1054 1057 1066 1068 1074 1077 1108 1111 1119 1120 1122 1125 1128 1131 1307 1357 1044 1045 925 1380 524 537 1381 1386 1008 969 930 891 935 929 187 850 889 895 887 1003 301 184 1013 195 1007 191 745 862 267 306 311 305 43 160 852 856 848 262 964 272 974 266 968 4 10 7 8 165 169 158 861 869 865 711 706 715 703 704 744 3 752 40 749 52 48 0\n1387 d 1380 1386 852 856 848 706 0\n1388 27 -8 -18 -32 -45 -55 339 0 1054 1055 1056 1057 1058 1063 1064 1066 1068 1074 1077 1091 1094 1095 1101 1104 1116 1117 1120 1122 1125 1128 1131 1008 969 930 813 926 1 2 935 808 822 929 818 187 538 889 812 31 891 895 887 1003 652 535 301 184 1013 546 195 1007 542 191 862 618 657 33 267 306 662 37 311 656 29 305 524 262 613 964 43 56 160 272 623 974 266 617 968 4 17 121 134 485 12 823 830 826 867 871 860 42 50 46 165 9 169 21 157 24 120 16 128 132 483 125 143 494 139 490 59 527 63 530 55 522 0\n1388 d 891 823 0\n1389 51 -18 -45 -46 224 228 233 259 269 -329 339 369 0 1054 1058 1066 1070 1075 1080 1081 1085 1090 1093 1094 1095 1096 1097 1098 1099 1122 1123 1125 1131 1132 886 1003 535 892 897 888 889 1007 929 1013 935 1009 931 581 540 545 539 407 511 524 628 1385 471 1351 548 899 1016 559 1026 555 1020 358 475 514 592 278 590 479 518 596 472 473 510 588 903 552 158 275 638 909 576 286 1229 904 583 282 522 532 1023 575 7 163 529 346 340 168 410 566 350 162 414 570 344 56 406 562 212 352 210 363 221 357 217 5 59 10 63 1 55 0\n1389 d 1351 0\n1390 -33 -5 -8 36 -219 377 0 1095 1096 1098 1099 1104 1107 1132 1022 697 1307 1387 1357 1044 1045 2 574 691 701 695 550 576 585 581 540 657 544 537 656 1364 662 548 1016 651 559 1026 588 555 1020 592 590 596 0\n1391 -5 -8 -32 377 0 1054 1056 1057 1089 1090 1093 1095 1096 1098 1105 1107 1114 1116 1119 1123 1125 1307 1387 1357 1044 1045 1 2 457 574 691 808 925 1388 471 1049 893 1022 697 671 701 695 459 550 576 667 563 468 585 674 1389 536 1390 554 905 931 557 935 549 929 782 899 538 850 909 544 903 540 473 512 464 479 788 814 475 476 792 818 516 854 786 812 520 858 5 44 31 509 847 12 42 29 50 37 46 34 9 0\n1391 d 1390 0\n1393 -40 5 -8 228 331 377 0 1093 1096 1123 508 547 1307 1044 903 909 905 1385 525 524 565 513 550 519 559 514 555 0\n1394 52 -8 -32 377 0 1057 1085 1086 1088 1093 1094 1095 1098 1099 1104 1107 1114 1117 1120 1123 1125 1132 665 782 899 1016 1391 1307 1387 1357 508 521 534 573 1044 1045 1 2 691 925 822 1388 1049 893 1022 697 1026 701 1020 695 590 446 550 576 563 585 1389 1393 512 824 863 902 520 830 910 516 826 906 592 867 931 596 871 935 588 860 929 651 42 538 546 542 423 657 662 656 407 420 524 427 530 419 527 404 443 416 455 412 451 47 788 50 792 44 786 0\n1394 d 1393 0\n1395 -32 -8 377 0 1060 1080 1086 1088 1089 1094 1098 1104 1105 1107 1307 1387 1357 1044 1045 1 2 340 457 574 691 925 1391 521 1394 81 1388 1049 893 1022 697 671 346 701 350 695 344 446 459 550 576 667 563 82 468 585 674 89 1389 666 86 651 464 423 657 662 656 420 524 427 530 419 527 443 451 455 0\n1395 d 1391 1394 1388 0\n1396 5 -8 377 0 1061 1080 1089 1094 1095 1097 1098 1104 1107 1122 1124 521 534 560 573 1307 1387 1395 1357 1044 1045 1 892 541 528 340 457 691 545 530 525 524 916 656 539 577 889 585 895 887 652 662 657 581 567 918 571 922 565 912 459 693 94 468 702 464 698 99 346 102 350 95 344 0\n1398 -51 -8 377 0 1095 1096 1098 1099 1104 1107 1122 1125 1132 887 1307 1387 1395 1357 1396 1044 1045 2 892 541 574 691 925 536 895 544 889 537 929 656 935 931 930 1049 1022 697 1364 701 548 1016 695 1026 550 576 1020 559 585 590 555 581 592 657 596 662 588 651 0\n1399 -8 377 0 1093 1094 1095 1104 1117 1120 1121 1129 1307 1045 1398 652 535 1387 2 822 1395 879 866 541 528 515 545 1396 1381 525 524 533 656 523 662 873 658 883 877 862 979 869 861 509 977 519 988 513 984 824 826 830 0\n1399 d 1398 1387 1395 1396 1381 0\n1400 -232 377 0 1107 1125 576 577 1307 1399 1357 1044 1045 924 691 929 695 935 701 930 697 1049 0\n1401 -216 -18 -45 233 255 335 0 1104 1124 525 524 916 656 922 662 918 657 581 0\n1402 -27 -5 -24 -35 139 377 0 1054 1075 1089 1090 1096 1098 1107 1114 1119 1123 1125 1132 1049 1307 1400 1399 1357 1022 697 1044 1045 924 898 846 457 574 691 701 585 695 581 459 550 554 905 931 468 557 909 935 464 549 903 929 788 782 1016 473 850 792 1026 858 786 1020 854 5 278 476 286 479 282 471 7 2 10 0\n1403 -14 -5 183 219 255 363 377 0 1054 1058 1075 1086 1089 1093 1094 1095 1096 1097 1098 1104 1114 1115 1116 1123 1125 1129 1131 1132 1307 1400 1399 1357 1044 1045 924 911 898 457 574 808 656 585 662 1401 657 658 526 581 564 554 567 905 931 570 909 935 562 903 929 795 512 551 538 557 546 549 542 782 1016 528 515 530 518 522 510 275 977 1402 1008 813 1013 818 1007 812 979 421 460 988 429 468 984 425 464 787 1021 60 801 792 1026 805 786 1020 799 5 278 57 286 63 282 55 7 1 10 0\n1403 d 1402 0\n1404 -24 -18 -45 147 172 180 185 197 216 221 257 288 0 1054 1056 1058 1063 1067 1074 1076 1077 1083 1092 1094 1110 1112 1114 1116 1125 425 464 542 659 60 762 788 814 528 177 294 307 765 530 311 521 522 305 757 56 290 173 729 781 807 63 297 180 792 818 55 289 172 786 812 1 27 261 118 5 31 733 39 10 741 7 8 737 35 386 1047 930 267 390 1399 272 379 924 266 497 935 121 929 130 499 126 505 502 0\n1405 -56 -18 -45 125 135 217 224 297 335 0 1074 1094 1096 1114 1124 4 5 266 786 272 792 267 782 230 554 918 557 922 549 916 521 525 530 0\n1406 30 -5 27 32 35 51 55 377 0 1054 1055 1056 1057 1058 1063 1067 1069 1071 1072 1074 1076 1077 1078 1080 1081 1082 1085 1086 1089 1090 1091 1092 1093 1094 1096 1097 1101 1103 1107 1108 1109 1112 1114 1115 1116 1123 1124 1125 1128 1130 1131 1132 1133 788 801 814 294 307 645 658 996 1009 969 930 541 528 515 177 1003 652 535 418 301 1307 1399 1357 1403 311 1013 1044 1045 924 911 898 223 340 457 691 808 407 420 511 524 641 305 1007 935 818 429 518 530 648 43 56 290 173 758 992 929 812 510 522 640 297 180 999 226 499 31 382 460 41 289 172 991 234 468 52 235 261 313 118 963 1015 1028 1404 974 501 618 696 968 505 701 497 695 28 613 550 563 623 617 355 472 485 1405 10 7 8 48 60 411 762 63 414 765 55 406 757 14 352 365 703 716 781 794 364 792 805 360 786 799 475 553 707 18 369 720 479 557 715 26 377 728 471 549 711 22 373 724 197 904 1021 488 566 917 1034 909 1026 492 570 922 1039 903 1020 484 562 916 1033 122 200 239 317 130 325 126 321 346 350 344 247 39 35 267 272 266 208 243 1139 204 0\n1406 d 1405 247 39 35 208 243 1139 204 0\n1407 35 -5 27 32 51 55 377 0 1054 1057 1058 1060 1062 1074 1076 1077 1080 1093 1094 1116 294 307 528 515 813 1003 652 535 418 301 1307 1357 1403 311 1044 1045 106 340 808 511 524 305 818 518 530 43 56 290 812 510 522 297 109 41 289 117 52 261 1406 113 267 345 272 350 266 344 4 82 10 7 48 87 60 91 63 79 55 0\n1407 d 1406 0\n1408 32 -5 27 51 55 377 0 1054 1075 1086 1089 1093 1096 1102 1104 1107 1114 1116 1129 1131 1132 541 515 1003 652 535 418 301 1008 813 1307 1357 1403 1013 1044 1045 457 691 808 407 420 511 524 628 654 1007 818 429 518 663 758 812 510 382 460 275 626 977 468 637 1404 696 701 695 550 1407 633 553 557 549 782 1016 979 988 984 787 1021 792 1026 786 1020 5 278 10 286 7 282 0\n1408 d 1407 979 988 984 282 0\n1409 55 -5 27 51 377 0 1054 1055 1064 1066 1067 1068 1074 1077 1081 1082 1086 1089 1092 1093 1094 1095 1101 1104 1111 1115 1116 1120 1121 1124 1125 1131 1008 930 813 1003 652 535 418 301 184 1307 1399 1357 1403 1013 1044 1045 924 911 872 859 457 808 407 420 511 524 537 654 1007 935 818 429 546 663 745 758 862 875 929 812 871 884 187 499 382 460 195 468 1404 501 618 505 497 262 613 623 617 355 1408 880 191 867 800 917 267 306 748 922 272 311 752 916 266 305 135 174 4 17 160 10 7 8 165 169 157 158 510 744 518 794 514 805 799 369 360 364 353 3 14 26 22 137 176 141 180 133 172 366 522 377 530 373 527 0\n1409 d 1408 360 364 0\n1410 -69 -22 -46 57 164 176 0 1081 1084 46 47 9 399 359 403 362 391 354 0\n1411 27 -5 51 0 1054 1057 1058 1065 1074 1077 1084 1086 1089 1090 1092 1095 1101 1104 1116 1125 1131 1047 1008 930 813 1003 652 535 418 301 1307 1399 1357 1403 1013 1044 1045 924 457 808 394 407 420 524 537 654 1007 935 818 429 546 663 758 929 812 148 499 382 460 1409 1 2 471 468 1404 501 618 505 497 262 613 623 617 355 472 479 475 476 145 156 152 267 306 272 311 266 305 4 43 56 12 1410 50 42 392 509 403 1154 399 522 60 55 63 0\n1411 d 1409 468 1404 145 156 152 0\n1412 -22 -45 -71 147 177 249 0 1058 1077 633 307 311 305 56 63 60 399 0\n1412 d 399 0\n1413 -55 -5 -18 -45 51 176 212 216 224 228 233 248 259 269 319 331 339 369 0 1058 1066 1084 1090 1093 1094 1102 1113 1120 1 2 769 301 1411 1389 471 893 866 528 515 164 870 530 518 522 510 55 158 392 626 168 637 403 1412 475 479 473 864 162 771 56 780 63 776 60 0\n1413 d 403 1412 0\n1414 -46 -5 -18 -45 201 233 235 331 0 1054 1060 1065 1067 1068 1071 1080 1090 1092 1094 1095 1098 1101 1104 1107 1108 1112 1113 1114 1122 1123 1134 588 471 1046 651 664 690 479 472 473 617 903 909 904 905 581 501 540 618 657 696 623 662 701 613 656 695 497 394 511 524 537 628 550 576 563 505 544 583 499 536 575 886 769 184 1411 223 340 925 1042 1051 1399 1049 859 1022 346 1413 350 3 344 79 82 225 91 234 230 150 189 194 188 173 1389 893 896 528 177 890 530 180 758 771 522 172 780 144 776 155 762 149 765 4 757 10 703 781 7 8 87 711 788 715 792 707 786 0\n1414 d 1389 0\n1415 -57 -18 -27 -45 81 105 141 216 289 303 363 0 1092 1094 1110 1112 1116 1119 1122 1134 7 8 1046 87 165 737 814 892 528 818 530 812 521 522 733 741 729 730 757 809 497 765 1042 758 1051 1399 885 846 896 890 499 850 505 858 502 854 0\n1416 11 -18 -27 -45 55 81 103 141 216 284 289 295 303 327 345 363 0 1054 1062 1066 1074 1076 1080 1094 1114 1122 1130 1131 1134 160 290 1046 169 1415 10 4 5 266 786 747 792 1005 888 992 788 1014 897 1010 893 294 996 528 297 999 530 522 289 991 261 339 1041 272 1051 267 1357 1049 113 106 346 117 350 108 344 0\n1416 d 1415 0\n1417 29 -18 -27 -45 55 67 81 103 141 147 216 283 295 303 327 345 363 0 1054 1057 1066 1071 1077 1080 1092 1094 1110 1111 1116 1119 1123 1125 1134 47 749 762 1046 51 753 1416 305 45 311 5 306 10 7 8 87 737 814 818 812 733 741 729 730 783 809 899 223 340 925 1042 1051 1399 1049 846 346 350 344 225 234 230 905 931 909 935 903 929 161 499 850 169 858 165 854 528 502 530 505 521 497 0\n1417 d 1416 0\n1418 22 -5 -18 -27 -45 55 80 147 212 216 224 233 291 303 327 331 363 369 0 1054 1056 1060 1062 1063 1075 1087 1092 1093 1096 1098 1099 1113 1114 1116 1119 1120 1122 1126 1132 436 475 514 553 592 518 557 510 549 41 158 275 743 860 80 431 782 1016 91 441 1026 1020 590 596 1414 119 278 941 938 286 949 1417 776 780 771 772 812 818 814 87 7 124 10 129 4 5 123 32 435 786 84 863 576 792 108 871 583 787 867 575 1023 892 106 1048 896 117 1399 890 113 846 499 850 33 858 38 854 28 502 497 505 0\n1418 d 1414 278 941 938 286 949 1417 0\n1419 52 -22 188 -296 0 1054 1056 1060 1062 1080 1092 1094 1095 1096 1105 1114 1116 1119 1120 1123 1124 1125 1132 80 548 665 782 899 1016 784 785 792 435 787 788 550 667 563 559 676 555 672 580 905 918 931 1048 1022 697 346 909 1307 1399 1357 1026 903 1045 924 911 859 846 106 340 808 1020 512 863 935 922 871 350 629 929 916 867 344 499 538 850 525 541 528 82 108 858 544 530 91 117 521 87 113 536 7 33 1003 652 418 1411 1403 815 854 394 819 502 1413 811 505 10 497 4 28 32 38 0\n1420 -56 -5 -18 -22 -45 125 151 188 224 0 1074 1096 4 5 266 786 1419 549 557 554 230 267 272 261 315 0\n1420 d 1419 315 0\n1421 -52 -5 -19 -27 -45 116 147 216 224 248 259 269 327 363 0 1054 1058 1060 1071 1077 1078 1080 1094 1095 1096 1098 1102 1104 1105 1107 1110 1112 1113 1116 1122 1131 549 666 557 625 651 690 553 637 701 633 695 307 658 1009 433 576 667 563 311 662 1013 676 305 656 1007 672 56 394 511 537 758 771 888 1048 1022 346 320 897 1307 1399 1357 893 1044 924 898 859 223 340 574 808 541 528 350 585 544 530 344 536 522 82 225 316 769 1413 234 323 780 1420 776 10 60 762 8 63 765 737 55 757 729 741 733 812 818 814 87 91 79 0\n1421 d 79 0\n1422 51 -5 377 0 1054 1060 1071 1078 1080 1092 1096 1098 1105 1107 1110 1116 1119 1125 886 1003 769 652 535 418 301 1307 1400 1399 1357 1044 1045 924 911 898 859 846 223 340 574 691 808 585 1411 1049 1022 346 350 344 82 225 316 1401 1403 511 628 697 701 695 433 550 667 563 671 674 320 199 234 394 323 1413 1418 1420 10 7 8 737 1421 80 548 91 559 87 555 814 931 818 935 812 929 733 499 850 741 858 730 854 497 502 505 0\n1422 d 1411 1401 1403 697 671 320 199 234 394 323 1413 1418 1420 1421 0\n1423 42 -27 -219 327 0 1095 1122 538 889 544 897 541 893 0\n1424 -27 -5 56 115 223 367 377 0 1054 1057 1060 1080 1084 1095 1096 1098 1099 1102 1104 1110 1113 1116 1125 1132 1049 1422 549 1307 1400 1399 1357 346 536 80 1044 1045 885 924 340 574 808 350 1423 585 344 929 578 82 935 550 91 931 559 581 555 540 657 397 592 631 544 537 656 662 651 1022 1026 1020 590 629 596 635 588 627 2 41 392 10 402 7 8 396 87 737 44 814 52 818 48 812 775 733 772 778 741 770 729 0\n1424 d 1022 0\n1425 46 -24 -32 56 92 100 104 172 0 1054 1063 1065 1066 1083 2 119 10 130 7 8 126 165 151 169 157 386 154 146 390 379 0\n1425 d 386 154 146 390 379 0\n1427 57 -22 -46 -49 56 68 164 176 0 1054 1057 10 1 42 50 1410 0\n1427 d 1410 0\n1428 37 -5 115 223 367 377 0 1054 1055 1063 1064 1067 1082 1090 1093 1094 1095 1097 1098 1115 1116 1121 1123 1124 1125 5 44 356 1422 549 1307 1400 1399 1357 536 899 1044 924 911 872 574 808 585 395 1424 930 813 935 818 929 812 148 538 544 540 541 581 567 905 918 909 922 903 916 122 161 473 512 135 174 525 564 876 570 884 562 880 795 800 805 799 18 369 382 1425 471 479 475 476 516 520 509 1427 7 8 12 126 3 130 14 118 26 22 137 176 141 180 133 172 366 522 377 530 373 527 0\n1428 d 395 1424 382 1425 1427 0\n1429 -161 -30 377 0 1062 1116 346 1307 1357 1049 1044 106 808 813 818 812 109 117 113 345 0\n1429 d 345 0\n1430 56 -5 57 77 115 223 367 377 0 1054 1059 1060 1062 1063 1068 1080 1114 1116 10 1422 1428 549 1307 1399 1357 1 2 536 6 80 782 1044 1045 885 106 340 808 68 121 786 76 792 69 70 788 812 1429 818 350 813 344 1423 82 108 188 91 117 87 113 124 189 128 194 120 183 0\n1431 52 -5 377 0 1054 1057 1060 1062 1063 1074 1077 1080 1093 1114 1120 80 548 782 1016 1422 1307 1399 1357 1044 1045 859 106 340 197 1428 786 792 787 788 1429 350 344 82 108 91 117 87 7 46 124 113 72 267 306 1430 4 13 266 272 261 302 310 303 45 51 40 41 3 510 119 129 123 512 863 518 871 515 867 0\n1431 d 197 1428 1429 91 117 87 113 1430 0\n1440 -27 -5 377 0 1095 1098 1125 1307 1400 1399 1357 1422 1431 1044 1045 885 924 574 691 536 1423 585 929 935 931 581 540 544 537 656 1049 1364 0\n1440 d 1049 1364 0\n1441 -5 377 0 1095 1096 1098 1123 1125 1307 1400 1399 1357 1044 924 898 574 585 1422 536 1431 549 1440 930 935 929 538 544 540 581 554 905 557 909 551 903 0\n1441 d 1422 1431 1440 930 0\n1442 30 -18 -45 -52 80 137 149 215 233 279 291 -296 319 335 365 0 1054 1057 1060 1066 1074 1077 1084 1094 1111 1114 1131 86 788 89 792 81 1 40 785 781 770 1003 301 1013 311 1007 305 745 43 160 52 731 262 272 266 4 10 7 48 398 749 752 744 158 392 169 402 165 396 528 524 530 0\n1442 d 785 781 731 0\n1445 216 5 -18 -22 331 0 1093 1094 1123 508 521 1154 530 526 528 564 516 1385 520 905 512 909 903 0\n1446 -22 5 -18 -45 233 267 331 335 0 1096 1107 1124 547 1445 525 916 922 918 555 581 559 696 550 701 695 0\n1446 d 1445 0\n1447 -216 -18 -45 123 212 219 233 261 267 303 331 335 339 0 1054 1057 1085 1086 1091 1095 1097 1099 1102 1104 1105 1107 1109 1113 1114 1116 1121 1123 1124 1125 1132 1134 525 524 1046 916 656 513 922 902 917 918 581 423 540 657 696 545 662 701 539 651 652 695 928 692 536 667 563 936 1042 482 508 560 1446 674 572 932 1051 592 631 666 568 1399 782 1016 410 488 872 493 487 589 596 588 2 910 906 787 1021 792 1026 786 1020 5 44 629 10 635 7 8 627 724 41 158 392 52 1149 48 879 775 883 877 771 778 770 716 728 720 409 415 404 419 427 421 812 818 813 0\n1447 d 910 906 813 0\n1449 -55 5 8 -18 22 -23 24 -32 33 -45 52 54 0 1054 1055 1056 1057 1058 1059 1061 1063 1066 1067 1068 1072 1074 1077 1080 1081 1082 1085 1088 1091 1099 1100 1101 1104 1106 1107 1108 1114 1115 1116 1120 1121 1122 1123 1124 1125 1128 1131 1132 1133 1 2 782 899 1016 482 521 885 924 911 872 859 358 592 618 657 696 905 918 931 340 691 808 701 909 922 935 695 903 916 929 446 680 122 161 863 174 486 876 187 889 871 494 884 897 867 490 880 893 709 787 943 125 800 1034 792 128 786 120 5 44 356 707 157 170 183 12 362 713 169 182 195 354 705 165 178 191 404 443 46 241 59 98 33 72 267 306 455 50 451 42 814 818 812 31 37 29 1021 1008 969 365 794 805 799 18 57 96 369 408 63 102 377 416 55 94 373 412 639 678 1029 21 689 1039 24 685 1033 16 346 350 344 70 76 68 1003 652 1013 662 1007 656 1229 262 272 266 238 245 237 613 964 1026 1020 603 600 301 623 974 1228 590 596 588 611 311 617 968 607 305 1136 0\n1449 d 1021 1008 969 365 794 70 262 613 964 1026 603 600 301 623 974 1228 590 611 311 617 968 607 305 1136 0\n1450 24 5 8 -18 22 -45 52 54 216 0 1054 1064 1066 1070 1082 1091 1094 1107 1114 1115 1120 1121 1123 1124 782 899 696 482 521 911 872 859 691 530 701 527 528 695 563 1385 216 905 918 909 922 903 916 161 863 213 486 876 219 494 884 490 880 138 800 1449 135 871 141 867 787 792 786 5 10 7 8 165 169 157 211 795 805 799 373 133 369 366 377 0\n1450 d 1449 135 871 141 867 787 373 133 369 366 377 0\n1451 -24 -18 -32 219 233 339 0 1095 1125 581 542 931 546 935 538 929 0\n1452 377 0 1054 1060 1066 1068 1069 1080 1085 1087 1088 1093 1094 1098 1104 1105 1106 1107 1110 1113 1116 1122 1123 1125 1307 1044 1045 1441 508 521 534 573 1400 585 1399 885 924 911 898 859 1357 223 340 691 808 1446 436 514 519 670 1447 530 527 528 1451 657 696 701 695 433 446 667 680 563 440 1385 905 931 909 935 903 929 161 187 889 897 893 1450 432 404 443 455 451 86 814 818 812 733 772 674 666 638 651 677 662 689 656 685 407 1229 416 307 1009 412 775 778 203 200 735 346 206 739 350 198 157 183 169 195 165 191 7 267 344 82 89 81 1 10 5 786 1442 0\n1452 d 1307 1441 1400 1399 1357 1446 670 1447 1450 674 203 200 735 346 206 739 350 198 344 1442 0\n1453 42 -18 -54 233 337 341 0 1094 1098 1122 1124 1125 1452 1047 577 928 889 583 934 575 926 521 885 911 897 922 893 916 528 525 530 0\n1454 216 -8 32 -42 0 1094 1121 879 528 530 521 522 874 882 1269 876 537 526 0\n1455 32 -8 -42 -45 257 0 1094 1095 1121 1122 892 879 541 528 1454 525 524 533 539 545 534 535 523 887 873 895 883 888 877 0\n1455 d 1454 0\n1456 215 -18 -32 -54 -216 -263 337 341 0 1094 1098 1103 1106 1452 1047 524 531 932 529 580 644 683 1453 687 680 681 578 643 584 649 573 639 523 0\n1457 22 -8 -18 -212 -259 320 -367 0 1093 1102 1120 1132 1452 1048 514 631 664 519 509 627 861 869 865 1023 635 629 1024 1020 0\n1457 d 635 1024 1020 0\n1458 -52 -5 -6 -8 -9 -14 -15 -18 -32 -35 320 333 0 1093 1102 1105 1123 1452 1048 900 908 666 1017 902 513 1457 633 672 516 517 510 626 637 629 673 669 0\n1458 d 666 1017 902 1457 517 673 669 0\n1459 -22 -6 -14 -32 -35 212 259 0 1093 1102 1105 1452 1048 672 633 676 668 630 516 634 520 509 627 0\n1459 d 516 634 520 627 0\n1460 -14 -8 -18 -42 -45 221 225 257 269 333 0 1090 1093 1095 1096 1104 1107 1122 1131 1134 1452 1047 656 539 1455 1046 662 545 893 1051 651 652 534 1042 1041 692 887 1004 700 894 693 890 862 1005 1012 1009 1458 548 665 558 552 473 512 1459 475 514 479 518 471 510 2 158 392 1149 0\n1460 d 1458 1459 0\n1463 6 -45 -54 216 233 269 0 1094 1098 1106 1107 1452 1048 677 690 701 695 576 680 583 689 575 685 521 527 530 0\n1463 d 701 0\n1464 215 -5 14 -35 0 523 1229 639 0\n1465 -45 -18 221 225 233 257 269 333 337 341 0 1094 1098 1103 1104 1107 1122 1125 1131 1134 1452 1047 1046 1051 1042 1453 929 935 924 1455 893 1460 524 641 654 661 1463 653 692 886 1003 700 897 693 888 578 1007 584 1013 573 1009 1464 522 532 640 529 648 644 0\n1465 d 1455 1460 1463 0\n1466 -6 -18 185 -215 243 255 267 341 352 364 0 1054 1058 1084 1085 1086 1092 1094 1097 1103 1107 1110 1113 1115 1116 1122 1125 1131 1134 1452 1047 1048 653 692 521 522 932 886 1003 769 418 808 925 1042 640 567 1014 428 935 1051 1010 929 1046 645 499 889 694 648 897 702 641 893 698 422 528 501 733 772 811 533 505 780 819 526 497 776 815 564 730 60 398 411 801 570 741 562 737 795 8 805 799 57 408 63 414 55 406 1 391 10 402 5 396 0\n1467 -14 -18 33 145 -215 248 252 263 361 0 1054 1058 1076 1078 1079 1084 1085 1094 1097 1103 1105 1106 1115 1133 1452 1048 643 567 521 522 630 291 330 681 1032 317 668 297 689 289 685 313 326 410 527 644 325 338 533 648 321 334 526 640 7 59 564 664 570 676 562 672 795 1029 397 1040 1036 800 805 799 57 408 63 414 55 406 1 391 10 402 5 396 0\n1468 -56 -18 64 295 303 0 1114 1116 1452 1047 4 5 32 811 819 815 788 786 792 0\n1468 d 786 792 0\n1469 52 -5 -18 64 88 201 279 303 333 0 1054 1078 1090 1110 1123 1452 1047 1048 314 782 899 909 903 473 479 471 2 1468 10 7 8 321 737 325 741 316 733 110 0\n1469 d 782 899 1468 110 0\n1470 -40 -18 -50 320 325 333 0 1121 1123 903 864 909 875 898 882 874 0\n1471 -8 -5 -18 32 -50 52 160 209 216 233 259 333 337 341 356 0 1056 1062 1080 1092 1105 1121 1452 1048 874 879 882 876 875 526 981 537 668 1269 676 499 1453 672 505 106 340 808 475 497 351 28 730 347 33 111 38 116 1469 0\n1472 32 -5 -18 -50 160 209 212 216 225 233 259 333 337 341 357 0 1056 1062 1080 1092 1093 1096 1119 1120 1125 1129 1452 1047 1048 879 866 515 518 510 860 977 870 987 1470 551 557 549 1471 924 846 935 929 499 850 1453 505 858 106 340 808 497 854 351 730 476 347 33 111 116 28 38 1469 0\n1472 d 1470 1471 28 1469 0\n1473 35 -18 33 160 197 209 -215 221 233 247 251 259 263 375 0 1054 1058 1076 1078 1085 1087 1088 1089 1094 1095 1098 1102 1103 1105 1106 1113 1122 1125 1129 1452 1047 1048 294 632 645 983 996 521 522 554 905 918 931 636 649 1467 407 511 524 537 532 544 536 886 769 1472 893 529 897 410 449 683 888 889 414 688 929 406 935 430 443 456 925 454 467 575 1043 583 976 576 987 682 448 461 981 291 57 772 317 668 297 780 676 289 776 672 313 60 436 325 63 441 321 55 435 7 1 5 10 0\n1473 d 1467 1472 0\n1474 -215 -18 33 160 185 197 209 221 233 243 255 267 352 364 375 0 1095 1125 1131 1452 1047 521 931 1466 625 638 664 677 1473 1010 1014 1002 1003 1043 536 925 544 935 538 929 0\n1474 d 1466 1473 0\n1475 -5 -18 65 88 207 215 219 225 303 316 328 333 337 0 1054 1084 1086 1090 1093 1094 1110 1113 1119 1120 1121 1122 1124 1452 1047 497 536 523 730 847 886 769 418 873 858 897 854 893 476 879 866 528 515 883 530 525 524 877 916 771 862 922 780 869 911 776 861 398 424 392 509 402 428 519 396 422 513 5 733 473 741 479 737 471 8 2 10 0\n1476 32 -8 -14 -18 -53 179 185 292 303 320 328 333 364 0 1054 1061 1084 1085 1086 1110 1113 1115 1116 1120 1122 1452 1047 892 866 895 869 887 861 769 418 392 780 428 776 422 398 411 733 811 402 415 819 396 409 815 5 96 798 99 801 102 804 94 796 1 729 10 741 8 737 0\n1477 -216 -18 111 147 179 185 211 215 228 255 292 303 320 328 333 337 364 0 1061 1079 1085 1088 1093 1094 1103 1105 1122 1124 1452 1047 1048 525 524 531 916 565 922 446 667 912 911 1476 893 529 897 410 449 644 886 415 453 185 302 653 409 445 157 326 638 664 96 391 649 676 643 672 330 514 338 519 334 513 98 1149 102 1 94 0\n1477 d 1476 0\n1478 50 -18 111 147 185 211 228 255 292 303 320 324 328 333 337 364 0 1094 1106 1121 1122 1124 1133 1452 1047 1048 405 522 873 884 1477 530 527 528 685 893 880 897 1034 885 886 653 677 689 680 681 565 915 921 913 1029 1039 1033 0\n1478 d 1477 1039 1033 0\n1479 -15 -8 -18 -32 -51 77 100 112 196 224 303 333 0 1058 1059 1062 1067 1068 1077 1080 1086 1088 1095 1097 1104 1107 1116 1122 1125 1134 1452 1047 1048 552 461 887 893 863 31 109 421 733 772 811 894 819 815 112 450 788 115 1382 1 107 68 340 691 925 1042 76 1051 69 1046 188 304 343 655 694 1006 538 928 351 702 936 347 698 932 189 306 423 540 657 567 918 193 310 427 544 661 185 419 536 170 443 508 560 454 571 448 565 57 174 876 182 1478 178 55 59 63 0\n1479 d 1382 0\n1480 -32 -18 77 100 111 112 147 185 196 211 215 224 228 255 292 303 320 328 333 337 364 0 1059 1067 1079 1088 1093 1094 1103 1105 1106 1122 1124 1452 1047 1048 893 897 885 886 185 302 1479 653 157 170 326 446 667 680 638 664 677 676 689 672 685 514 449 527 644 519 453 530 649 525 524 643 916 513 330 922 338 912 334 445 176 391 181 1149 175 1 69 68 76 0\n1481 17 -18 77 100 111 112 147 185 196 211 215 224 228 255 303 333 337 0 1094 1121 1124 771 862 1005 888 875 1478 1480 879 528 882 530 874 525 911 916 922 0\n1481 d 1478 1480 0\n1482 32 -17 -18 111 147 185 211 215 220 228 255 303 328 333 337 364 0 1054 1058 1084 1085 1086 1088 1093 1094 1110 1112 1113 1116 1120 1121 1122 1124 1452 1047 892 879 866 528 515 895 530 519 525 524 916 877 565 513 922 883 446 863 912 911 873 869 887 861 769 418 392 428 422 733 772 811 780 819 776 815 60 398 411 762 450 402 453 396 445 5 404 415 409 57 759 63 765 55 757 1 729 10 741 8 737 0\n1483 54 -18 148 160 185 197 209 215 221 225 229 255 333 337 341 364 0 1061 1062 1068 1070 1077 1079 1080 1088 1089 1092 1093 1094 1095 1096 1097 1105 1106 1122 1124 1125 1452 1047 1048 340 808 925 932 351 935 216 347 929 33 72 111 189 306 499 538 850 889 310 505 544 106 457 467 148 187 193 116 1475 508 547 560 558 571 1481 1482 893 897 885 886 653 302 185 664 677 326 157 209 220 1479 446 667 680 676 689 672 685 514 449 527 519 453 530 525 524 916 214 513 922 95 329 912 338 445 334 391 98 1149 102 1 94 0\n1483 d 106 457 148 187 116 1475 1481 1482 1479 0\n1484 15 -42 -54 215 221 233 263 0 1094 1095 1098 1106 1452 1048 576 680 583 689 575 685 534 527 545 530 539 524 0\n1485 -216 -18 -42 147 160 179 221 248 252 263 337 371 0 1054 1061 1078 1079 1084 1085 1088 1095 1105 1106 1124 1452 1048 525 524 916 539 630 643 922 545 317 668 330 681 912 535 689 679 302 685 664 313 326 410 449 676 325 338 415 672 321 334 409 397 7 98 96 447 102 453 94 445 1 391 10 402 5 396 0\n1486 33 -18 185 197 209 221 245 257 269 0 1077 1094 1095 1098 1101 1102 1103 1104 1106 1107 1122 1130 1131 1134 1452 1047 1048 554 567 580 905 918 931 1465 304 343 616 655 694 1006 1045 622 661 700 1052 967 1474 1483 1453 692 1043 625 638 677 989 1002 1028 1014 1010 307 632 645 996 310 636 649 1000 1484 578 584 573 523 405 1485 530 527 528 685 893 689 681 643 994 537 888 544 897 536 886 0\n1486 d 1465 967 1474 1483 1484 1485 0\n1487 54 -15 233 -341 0 1098 1125 574 925 584 936 578 928 0\n1488 42 -15 -18 -33 185 197 216 233 -329 0 1054 1062 1085 1086 1087 1089 1094 1098 1110 1113 1116 1122 1452 1047 577 889 932 1487 583 897 575 886 508 521 1385 530 564 527 526 407 420 1154 427 436 419 404 430 456 416 441 467 412 435 461 775 5 109 733 772 811 778 770 729 807 741 819 737 815 8 112 10 115 1 107 0\n1489 -228 -5 -17 50 216 -229 -265 0 1097 1106 1130 564 569 522 990 526 562 1464 678 996 689 1000 681 994 0\n1490 215 -5 -15 -17 -32 -33 -54 216 269 323 0 1094 1097 1106 1107 1121 1124 1125 1130 1133 1134 1452 1047 1048 523 530 932 990 527 685 568 1489 565 572 876 915 561 884 880 917 995 1034 921 1000 913 994 924 681 1032 936 689 1038 927 677 1030 692 1041 700 1051 694 1046 0\n1490 d 1489 0\n1491 228 -5 -15 -18 -32 -33 -50 181 193 197 229 323 0 1054 1058 1070 1085 1088 1089 1097 1110 1111 1112 1113 1121 1122 1452 1047 565 570 893 874 213 876 562 885 884 210 444 897 880 221 454 888 761 217 448 59 57 408 759 63 414 765 55 406 757 1 456 729 742 768 467 461 733 772 741 780 737 776 8 749 10 753 5 747 0\n1492 -15 -18 -32 -33 185 197 216 233 269 0 1054 1058 1085 1088 1089 1094 1095 1098 1109 1111 1112 1113 1122 1124 1125 1452 1047 932 893 581 1487 540 1488 929 578 933 584 926 573 885 911 872 897 888 1490 522 532 529 410 449 566 1491 564 526 916 407 537 922 414 544 917 406 536 443 456 769 454 467 448 461 57 720 759 772 780 776 60 749 762 63 765 55 757 1 716 742 728 753 724 747 8 5 10 0\n1492 d 1488 1490 1491 0\n1493 -50 -5 -18 65 72 143 152 156 224 251 260 303 0 1054 1057 1058 1060 1065 1067 1078 1079 1080 1087 1096 1098 1105 1107 1125 1452 1047 1048 289 640 313 326 339 664 690 325 338 676 321 334 672 7 46 85 59 176 436 553 63 557 55 549 1 40 80 431 10 51 90 441 4 5 84 435 45 342 693 576 173 351 702 180 347 698 172 150 423 462 501 540 579 618 657 144 1486 583 155 932 575 149 925 928 936 0\n1494 14 -5 -18 -32 -42 65 84 101 113 152 156 221 224 243 260 264 303 364 0 1054 1061 1065 1066 1067 1068 1070 1071 1076 1094 1095 1098 1103 1106 1131 1452 1047 1048 524 537 641 542 191 544 423 462 501 579 618 657 696 228 536 1486 1003 184 1492 1014 194 576 1010 188 583 294 645 56 160 290 173 575 648 297 223 233 227 212 1493 171 522 182 530 178 527 98 215 685 102 219 689 678 211 94 144 157 1 155 169 149 165 4 7 10 0\n1494 d 1493 0\n1495 -32 -18 -33 185 197 216 221 233 245 257 269 0 1054 1058 1065 1067 1068 1071 1077 1078 1079 1080 1094 1095 1098 1101 1104 1106 1125 1134 1452 1047 1048 932 1492 550 576 667 680 563 583 1385 575 223 340 808 925 1042 936 1051 928 1046 304 343 655 1006 351 661 347 33 150 189 228 306 233 310 227 95 316 329 616 622 1494 526 539 174 545 535 302 653 313 326 677 325 338 689 321 334 685 7 59 176 527 180 530 522 172 144 183 155 194 149 188 4 56 10 63 1 55 0\n1495 d 1492 616 622 1494 0\n1496 23 -5 -11 -33 -38 113 216 221 228 233 -300 0 1068 1088 1095 1097 1098 1115 1124 1125 1452 1047 449 566 932 570 562 444 795 912 454 805 448 800 576 919 583 923 575 915 925 526 936 537 928 544 188 536 194 184 0\n1498 -228 -5 -11 113 216 221 233 -341 0 1068 1095 1098 564 563 1487 526 575 537 583 544 577 536 188 184 194 0\n1499 -232 -11 -50 109 113 228 0 1067 1068 576 577 565 188 174 194 180 183 172 0\n1500 -72 -5 -18 -33 -50 109 113 216 221 233 257 0 1068 1098 1104 1106 1125 1134 1452 1047 1048 56 57 932 799 1498 1496 685 1499 583 575 925 1042 1487 936 1051 680 928 1046 689 188 655 677 194 661 653 184 0\n1500 d 1498 1496 1499 0\n1501 -51 -5 -18 -50 65 72 147 152 156 224 255 260 303 0 1054 1057 1058 1060 1065 1067 1078 1079 1080 1087 1095 1096 1105 1107 1452 1048 536 302 653 313 326 339 664 690 325 338 676 321 334 672 7 46 85 59 176 436 553 63 557 55 549 1 40 80 431 10 51 90 441 4 5 84 435 45 342 693 173 351 702 180 347 698 172 150 540 144 544 155 538 149 0\n1502 54 -5 -18 -50 72 113 221 233 257 -341 0 1054 1058 1065 1067 1068 1071 1076 1077 1078 1079 1080 1095 1104 1125 1131 1134 1452 1047 1048 223 340 808 925 1042 931 1487 581 936 1051 550 667 423 462 618 696 928 1046 304 655 1006 661 343 351 347 150 228 233 227 316 329 33 306 310 1501 1003 535 184 1014 545 194 1010 539 188 294 524 290 173 297 1495 289 177 313 326 180 325 338 172 321 334 144 7 59 155 63 149 55 4 1 10 0\n1502 d 343 33 306 1501 0\n1503 51 -15 -18 -42 -50 72 197 221 288 292 0 1054 1058 1085 1087 1089 1095 1110 1112 1113 1116 1452 1047 769 535 780 545 776 539 60 411 762 407 63 765 414 55 757 406 1 729 807 430 456 467 461 733 811 741 819 737 815 8 437 10 441 5 435 0\n1503 d 456 467 0\n1504 216 -18 -33 185 197 221 233 245 257 269 0 1054 1058 1063 1067 1068 1070 1076 1078 1084 1093 1094 1095 1098 1102 1104 1112 1113 1122 1124 1125 1130 1131 1134 1452 1047 1048 932 1495 892 528 515 190 177 530 521 522 1500 1502 575 583 576 577 929 933 926 885 911 896 890 758 771 1005 992 1503 536 544 537 526 174 213 915 180 923 172 919 118 183 209 761 995 194 221 765 999 188 217 757 991 290 59 293 768 1002 1041 63 297 780 1014 1051 55 289 776 1010 1046 1 313 398 632 655 661 653 625 636 630 317 325 321 7 124 10 129 4 5 123 396 512 402 518 392 510 0\n1504 d 1495 1500 1502 896 1503 0\n1506 -113 -33 -42 -50 -54 108 112 119 0 1067 1068 1071 1079 1452 1048 189 195 183 224 172 211 180 327 176 334 338 329 227 230 231 0\n1506 d 195 230 231 0\n1507 -42 -15 -33 -50 76 104 108 112 -216 221 233 0 1054 1059 1065 1066 1068 1094 1095 1097 1098 1452 1047 578 932 525 524 1487 565 584 539 573 545 523 535 533 527 528 568 569 562 210 1506 193 191 185 72 150 144 157 76 155 169 68 149 165 1 4 7 10 0\n1507 d 1506 0\n1508 11 -15 -33 -50 185 -216 221 233 0 1094 1097 1098 1103 1104 1106 1107 1122 1125 1131 1452 1047 1048 69 160 186 173 932 581 525 524 565 1487 657 696 1507 577 928 889 583 936 575 924 521 560 531 571 566 685 529 892 895 887 1003 652 662 656 694 1006 700 1014 692 1010 638 677 645 689 649 681 643 0\n1508 d 1507 0\n1509 42 -50 -54 -108 -216 -228 233 257 269 -341 0 1094 1097 1098 1103 1104 1106 1107 1122 1125 1131 1452 1047 1048 577 928 889 524 583 936 575 924 521 560 531 571 566 685 529 892 895 887 1003 652 662 656 694 1006 700 1014 692 1010 638 677 645 689 649 681 643 0\n1510 1 -11 -19 56 -61 0 1055 1057 1058 14 40 26 17 18 6 58 44 53 52 64 60 48 0\n1510 d 53 52 64 48 0\n1511 55 -11 -18 -20 -32 56 91 103 307 331 0 1054 1055 1063 1066 1091 1093 1096 1108 1123 10 7 8 165 169 161 903 22 909 904 905 711 1510 3 470 704 715 707 6 17 121 130 126 489 353 1152 357 26 1155 514 553 485 492 15 484 508 547 519 558 513 552 524 563 1385 0\n1511 d 903 22 909 1510 715 353 1152 26 1155 485 15 0\n1512 10 -1 -19 -42 65 91 -199 209 0 1056 1063 1090 1092 30 37 29 121 130 126 476 479 472 496 500 506 0\n1512 d 30 121 496 500 506 0\n1513 -19 -1 -14 -18 -32 -42 -46 56 57 -75 91 103 185 -199 209 331 0 1057 1060 1062 1066 1081 1086 1093 1095 1105 1108 1113 1116 1452 1047 1048 9 165 539 34 710 169 161 513 1512 6 83 707 713 705 768 807 67 469 536 543 542 462 579 618 657 696 1486 932 359 44 356 362 354 417 428 422 109 772 811 780 819 776 815 47 86 112 50 89 115 42 81 107 509 665 1487 519 667 514 676 672 0\n1513 d 1512 67 469 359 44 356 0\n1514 56 -5 -11 -14 -18 -20 -21 -32 -42 -51 185 209 307 331 0 1054 1060 1064 1066 1068 1090 1095 1096 536 188 539 191 543 192 542 185 462 618 657 696 118 131 157 1486 1511 1 2 12 68 471 1513 85 163 168 162 473 551 479 475 476 555 559 548 81 89 139 83 143 6 134 0\n1514 d 1511 1513 85 163 139 83 143 6 134 0\n1515 19 -1 -5 -31 -56 -68 91 0 1054 1057 1063 1090 1093 7 46 4 13 51 3 41 510 124 129 123 473 512 518 514 470 477 481 0\n1515 d 124 470 477 481 0\n1516 57 -1 -19 -56 -272 0 1054 1108 9 13 710 714 3 704 0\n1516 d 13 710 3 704 0\n1517 -1 -5 -11 -18 -20 -26 -31 -32 -50 -56 91 103 -272 -284 331 0 1054 1058 1066 1067 1108 1109 1111 1120 1121 55 707 880 178 745 45 1515 165 169 161 864 1516 8 11 724 2 120 170 182 174 877 881 874 859 870 865 711 712 705 716 742 728 753 720 749 58 61 62 0\n1517 d 1515 1516 711 712 58 61 62 0\n1518 -21 -5 -11 -14 -17 -18 -26 -32 -42 -50 -51 -108 185 209 307 315 331 0 1054 1055 1056 1057 1064 1067 1068 1085 1086 1094 1119 1452 1047 174 188 526 523 533 527 191 192 185 118 131 157 170 181 176 1514 4 5 136 45 747 142 138 854 858 849 708 1517 1 14 27 40 51 46 47 412 11 9 21 34 25 38 19 32 408 421 416 427 404 419 0\n1518 d 191 192 1514 1517 40 11 0\n1519 -50 -15 -18 -33 185 209 -216 221 233 257 269 0 1067 1068 1070 1071 1094 1095 1097 1122 1124 1125 1452 1047 525 524 932 1487 565 916 1508 175 1509 539 188 929 545 933 534 535 926 523 885 911 846 533 922 527 528 917 568 893 569 897 562 888 210 898 820 1518 189 194 183 172 224 228 232 179 178 225 214 220 215 0\n1519 d 1508 1509 898 820 1518 228 179 225 215 0\n1520 28 -10 -54 59 63 -176 179 197 -228 287 0 1055 1056 1084 1085 1089 1097 1112 1113 1115 1452 1047 21 34 25 38 19 32 408 759 798 772 416 767 460 466 458 391 402 398 776 412 763 780 566 800 768 571 804 561 796 0\n1520 d 460 0\n1521 26 -14 -18 -33 -41 -54 -176 217 -228 233 323 0 1084 1097 1098 1113 1120 1121 1122 1124 1125 1452 1047 878 917 932 916 883 922 877 911 771 862 888 926 933 929 577 583 575 560 571 566 529 892 866 895 869 887 861 769 392 780 402 776 398 0\n1522 5 -14 -26 -176 217 221 -228 287 323 -341 0 1084 1095 1097 1113 1120 1121 1122 1125 1452 1047 534 560 564 545 571 539 566 928 889 529 936 892 879 866 924 895 883 887 877 769 771 862 780 869 776 861 398 392 402 0\n1523 17 -14 -26 -51 179 -277 287 0 1085 1109 1112 1113 758 771 767 763 411 775 415 409 778 770 720 716 728 0\n1523 d 778 720 716 728 0\n1524 1 -14 -18 -33 -41 -54 57 107 179 197 215 217 221 -228 233 287 323 0 1054 1084 1085 1088 1095 1097 1098 1112 1121 1452 1047 1 14 27 932 10 4 5 396 1520 1521 724 1522 575 583 577 539 545 535 1523 877 883 879 529 410 449 566 415 571 409 561 447 759 453 767 445 763 391 398 402 0\n1524 d 1520 1521 1522 0\n1525 -17 -14 -41 -54 215 217 251 257 269 323 0 1103 1104 1106 1121 1133 1134 1452 1048 877 883 878 879 1036 529 644 683 649 643 681 1032 1040 1028 1029 1043 1052 1045 656 662 651 679 687 0\n1525 d 687 0\n1527 -42 -14 17 -18 -33 -41 -54 107 179 197 215 217 221 -228 233 287 323 0 1095 1122 1124 1125 1452 1047 929 539 932 758 888 916 933 545 926 535 885 897 893 1319 911 922 917 1523 1524 8 724 0\n1527 d 1319 911 1523 1524 724 0\n1528 -15 -18 -33 185 197 209 -216 221 233 257 269 0 1094 1097 1098 1103 1106 1107 1122 1125 1131 1452 1047 1048 932 525 524 565 1519 171 405 522 639 756 873 531 1487 1525 1005 888 1527 577 928 583 936 575 924 560 571 566 685 529 892 895 887 1003 1374 1014 656 1010 694 645 700 649 692 643 677 681 689 0\n1528 d 1519 1487 1525 1527 0\n1529 -54 15 -18 -33 113 185 195 215 -216 221 233 257 267 292 320 327 328 364 0 1054 1061 1084 1085 1086 1103 1104 1105 1106 1110 1115 1116 1124 1133 1134 1452 1047 1048 692 458 525 524 667 680 638 651 664 677 391 404 417 916 662 676 689 428 656 672 685 422 1045 397 410 644 733 811 1052 402 415 649 1043 396 409 643 1028 5 96 798 1032 1040 1036 800 917 804 922 912 796 729 807 741 819 737 815 8 99 10 102 1 94 0\n1530 17 15 -18 32 -33 185 195 -216 221 233 257 267 0 1094 1095 1097 1103 1104 1106 1122 1124 1125 1133 1134 1452 1047 1048 771 862 1005 888 892 528 190 680 563 525 524 932 895 533 916 1529 925 1042 936 1051 928 1046 539 655 545 661 534 535 653 638 677 689 685 566 644 570 649 562 643 912 1029 1032 922 1040 917 1036 0\n1530 d 1529 0\n1531 32 15 -18 -33 185 195 -216 233 257 267 0 1054 1058 1076 1078 1084 1085 1086 1093 1094 1095 1096 1097 1102 1103 1104 1113 1120 1121 1122 1125 1131 1452 1047 1048 892 879 866 541 528 515 525 524 550 563 932 533 1530 877 883 873 872 523 508 534 547 560 519 545 559 572 513 539 555 568 863 928 889 397 631 410 644 869 936 895 861 925 887 392 626 692 458 1003 769 652 418 402 636 638 404 662 428 396 630 649 415 656 422 5 317 643 409 1006 772 291 57 1014 780 1010 776 294 60 297 63 289 55 313 1 325 10 321 7 0\n1531 d 1530 0\n1533 42 -14 -32 -33 -41 185 195 221 224 257 267 269 0 1054 1061 1077 1078 1079 1084 1085 1093 1094 1096 1098 1102 1103 1104 1117 1122 1124 1125 1131 1132 1133 1134 1452 1047 1048 577 928 889 526 932 698 893 936 897 579 924 925 886 583 575 692 458 508 521 547 625 638 651 391 404 531 559 662 529 555 656 410 644 397 514 631 1006 1045 415 649 402 519 636 1052 409 643 396 513 630 1043 96 330 1032 5 824 317 1002 1015 1028 1040 1014 1036 1010 917 307 304 310 302 313 326 325 338 321 334 7 98 10 102 1 2 94 822 912 830 922 826 916 1023 1018 1027 0\n1533 d 304 0\n1534 24 -18 0 1089 1095 1097 1098 1103 1104 1106 1107 1124 1133 1134 1452 1048 423 501 579 657 462 540 618 696 1486 1504 525 524 916 1528 459 550 693 576 680 563 583 466 700 1531 1533 539 545 534 535 575 1042 1051 1046 655 661 653 638 677 689 685 566 644 570 649 562 643 912 1029 1032 922 1040 917 1036 0\n1534 d 462 540 618 696 1486 1504 1528 466 700 1531 1533 0\n1535 54 -18 0 1107 1134 1452 1048 691 1534 698 702 694 1046 1051 1042 0\n1535 d 1042 0\n1536 221 -24 -51 -54 -220 -232 328 -340 0 1095 1098 1122 1125 545 542 534 892 575 895 582 887 581 924 931 935 0\n1537 267 -24 -42 -45 -51 -54 -220 -256 -340 -363 0 1095 1098 1104 1107 1122 1125 1131 1452 1047 1048 692 698 651 702 662 693 658 578 1010 1011 1007 888 1536 541 543 893 536 897 573 885 584 926 580 933 932 0\n1537 d 1536 0\n1538 -221 -18 -51 -220 232 -328 0 1095 1098 1122 1125 1452 1047 541 889 1534 893 929 894 887 924 935 931 581 585 573 536 543 0\n1538 d 543 0\n1539 -45 -14 -18 -42 -51 0 1054 1058 1067 1068 1070 1073 1077 1078 1093 1094 1095 1098 1102 1103 1104 1107 1120 1121 1125 1131 1134 1452 1047 1048 1046 656 1534 1535 929 539 1051 698 1041 1004 1537 690 699 653 695 660 576 659 307 645 1009 1012 1005 890 632 1538 545 542 534 879 866 528 515 190 177 575 583 580 932 933 926 872 859 883 870 877 864 174 213 525 512 180 530 518 522 510 640 172 626 648 183 209 636 642 194 221 630 188 217 317 56 303 59 254 310 63 302 55 248 313 1 259 325 253 321 4 7 10 0\n1539 d 1537 632 1538 0\n1540 45 -51 -54 -269 0 1104 1107 1131 1134 1452 1047 694 1045 702 1052 690 1043 653 655 661 658 1010 1006 1014 1002 0\n1540 d 655 1006 1002 0\n1541 -220 -18 -51 0 1452 1048 537 1534 1535 698 1540 538 1539 0\n1541 d 538 1539 0\n1542 221 -24 -51 216 220 0 1094 1095 544 542 536 528 521 530 0\n1543 8 -24 -42 -45 -51 -231 256 -329 -340 -363 0 1098 1104 1107 1122 1125 1131 1452 1047 1048 885 924 698 897 888 1007 1011 1010 658 661 653 690 702 693 578 582 581 931 935 0\n1543 d 935 0\n1544 -42 -18 -51 0 1095 1098 1104 1107 1122 1125 1131 1134 1452 1047 1048 929 1534 1535 698 1540 1046 1051 1041 1004 1541 539 524 654 1542 541 546 893 534 575 1543 887 926 933 932 580 583 576 695 699 692 651 663 659 1009 1012 1005 894 890 0\n1544 d 1541 1542 1543 894 890 0\n1545 -215 -8 -32 -33 216 228 324 336 0 1094 1097 1121 1124 521 522 532 874 529 882 566 878 570 562 912 919 923 0\n1545 d 919 923 0\n1546 216 -5 -8 -14 -32 -33 324 0 1094 1097 1121 1124 526 564 915 1545 523 530 873 527 884 568 880 917 921 913 561 572 0\n1546 d 572 0\n1547 215 -5 -9 -14 -32 -216 -228 251 324 0 1094 1097 1103 1121 1133 531 523 529 873 566 644 884 571 649 880 561 643 1034 1030 1032 1038 0\n1548 4 -14 -18 -23 -51 185 291 299 0 1054 1062 1084 1086 1110 1116 1452 1047 391 417 770 1534 1535 428 729 807 425 422 398 109 733 811 402 741 819 396 737 815 5 8 112 10 115 1 107 0\n1549 185 -14 -15 -18 -23 -50 -51 288 292 299 0 1086 1089 1112 1116 1534 1535 425 762 765 757 768 807 1548 419 458 427 421 461 812 465 818 464 814 0\n1549 d 1548 0\n1550 -39 -14 -15 -18 -51 -185 -303 0 1085 1086 1088 1094 1097 1103 1107 1112 1113 1115 1116 1133 1452 1047 1048 422 812 807 808 1534 424 426 816 770 698 776 419 815 777 1540 404 443 450 801 773 695 454 758 699 448 692 408 798 638 416 804 412 796 527 566 644 561 1029 649 571 643 565 1032 525 1040 530 1036 522 761 757 765 0\n1551 -257 -8 -15 -18 -51 251 255 0 1085 1086 1088 1094 1097 1098 1104 1113 1116 1122 1125 1131 1134 1452 1047 1048 657 658 663 1535 1544 887 698 1010 654 926 577 928 889 895 1540 934 892 1046 931 1051 581 1041 585 1004 573 1011 1007 758 771 875 1546 525 565 1547 522 533 527 568 569 562 444 795 1549 424 776 412 780 768 809 1550 421 811 429 817 417 814 406 451 413 455 409 447 0\n1551 d 1011 1547 568 569 1549 1550 0\n1552 -23 -5 14 -17 -32 263 0 1094 1106 1130 1452 1048 685 529 524 689 532 681 523 1464 994 990 996 1000 0\n1553 267 -8 -18 -51 0 1054 1058 1085 1086 1088 1094 1098 1104 1107 1110 1111 1112 1113 1122 1125 1131 1134 1452 1047 1048 1534 1535 1544 887 698 926 577 928 889 895 1540 702 934 892 1046 693 931 1051 581 1041 585 1004 573 692 638 677 651 1551 659 1009 1012 1005 662 656 407 420 524 1552 410 449 527 414 530 522 406 417 443 429 454 425 448 60 749 762 775 57 759 63 765 55 757 1 729 742 768 753 779 747 773 5 733 10 741 8 737 0\n1553 d 692 651 1551 662 0\n1554 14 -6 217 253 0 1094 1103 524 530 522 640 648 641 0\n1554 d 641 0\n1555 216 -5 -8 -14 -32 -33 0 526 876 1546 0\n1555 d 1546 0\n1556 23 -5 -6 -8 -18 -32 -33 228 0 1094 1097 1103 1124 1133 1452 1048 527 566 644 1554 570 1555 562 525 533 912 1029 916 523 922 639 917 649 1036 643 1040 1032 0\n1557 39 -14 -50 -181 -185 289 0 1085 1086 1112 1113 1452 1047 421 411 429 776 417 406 413 409 759 765 757 768 780 772 0\n1557 d 772 0\n1558 -185 -14 -17 -23 -50 -51 289 0 1085 1086 1112 1113 1452 1047 424 776 412 1557 773 422 777 426 419 404 416 408 760 766 755 770 0\n1558 d 1557 777 426 770 0\n1559 -39 -14 -17 -18 185 196 0 1085 1086 1088 1094 1103 1104 1106 1107 1113 1115 1116 1124 1133 1452 1047 1048 812 422 461 1534 1535 428 446 693 680 698 425 417 418 702 1540 411 690 656 653 660 659 645 773 775 779 768 809 816 815 450 801 453 445 678 795 912 1029 689 805 685 799 527 408 414 406 522 639 530 649 525 643 916 1032 922 1040 917 1036 0\n1559 d 773 775 779 0\n1560 -14 -8 -18 -51 0 1054 1058 1084 1085 1086 1094 1098 1104 1107 1110 1112 1121 1122 1125 1131 1134 1452 1047 1048 887 1553 1534 1535 1544 690 698 926 577 889 928 653 934 895 931 892 581 585 573 1555 525 699 1540 656 1046 1051 1041 1004 695 563 660 659 1009 1012 1005 877 459 1556 529 531 522 874 881 880 761 1558 425 60 398 411 1559 421 733 427 419 391 404 402 415 396 409 5 57 759 63 765 55 757 1 729 10 741 8 737 0\n1560 d 699 1540 695 660 459 1556 1558 1559 0\n1561 -8 -18 -51 0 1094 1098 1104 1122 1125 887 1544 1534 1535 577 889 928 926 895 934 892 931 581 585 573 1560 524 654 1553 690 653 661 658 1464 532 529 1554 644 0\n1561 d 1560 1553 658 0\n1562 -51 -18 0 1125 1452 1047 1535 1544 928 1561 924 936 932 580 918 1453 0\n1562 d 1544 1561 0\n1563 14 -18 0 1094 1095 1104 1107 1130 1131 1134 1452 1048 524 537 654 1534 1562 698 1003 535 546 542 528 530 522 652 663 659 645 996 1009 1554 1013 690 702 694 1046 1007 992 999 991 1051 1041 0\n1563 d 652 663 659 694 1046 1007 1051 1041 0\n1564 32 -14 -54 216 219 0 1094 1095 1098 1121 1125 1452 1047 879 541 528 526 545 530 876 539 521 522 882 577 575 874 583 924 580 932 936 928 0\n1564 d 928 0\n1565 -8 -5 -14 -32 -50 216 -231 264 371 0 1098 1121 1133 1452 1048 874 1555 526 580 876 583 882 576 878 1036 1040 1032 682 0\n1565 d 682 0\n1566 -215 -18 216 0 1054 1058 1070 1073 1091 1094 1097 1098 1103 1106 1107 1110 1112 1115 1121 1122 1127 1452 1047 1048 521 522 532 1534 1535 1562 1563 575 698 886 535 526 1564 213 486 564 876 893 529 897 488 566 644 889 492 570 484 562 210 678 1029 221 683 249 951 795 688 1565 924 872 1451 884 580 582 880 578 761 800 956 693 961 702 690 640 648 642 955 732 217 59 254 259 253 4 805 799 57 759 63 765 55 757 1 729 10 741 8 737 0\n1566 d 221 683 249 951 795 688 1565 217 805 0\n1567 5 -18 216 0 1094 1098 1106 1122 1124 1452 1047 1048 521 534 573 1534 1535 1562 1563 530 1564 886 526 527 893 564 685 897 1385 889 580 918 584 1451 578 924 680 689 678 913 921 915 0\n1567 d 915 0\n1568 216 -18 0 1054 1061 1067 1085 1086 1094 1106 1110 1111 1112 1115 1121 1122 1130 1452 1047 1048 1535 1562 1563 886 535 418 526 174 876 1564 893 897 888 1566 530 527 685 1567 523 171 405 756 873 990 182 884 178 880 98 761 800 995 766 1000 760 994 96 408 798 681 102 416 804 689 412 678 424 749 796 94 428 729 742 1 422 753 733 747 741 5 737 10 8 0\n1568 d 1564 1566 1567 0\n1569 50 -5 -14 -32 -216 228 -373 0 1094 1097 1103 1133 522 639 531 529 566 644 570 649 562 643 1029 1032 1040 0\n1570 7 -18 280 304 0 1054 1055 1062 1084 1085 1086 1088 1103 1110 1111 1116 1124 1131 1133 1452 1047 1048 729 742 807 812 1534 1535 1562 1563 1568 741 819 421 1003 418 525 737 815 429 916 8 21 450 425 398 411 749 753 109 112 115 107 1 14 10 25 4 5 19 396 747 408 447 402 1005 414 453 391 1014 406 445 1010 639 912 1029 645 922 649 917 643 1036 1032 1040 0\n1570 d 109 112 0\n1571 39 -18 -26 -50 -53 0 1086 1112 1115 1116 421 733 811 1534 1535 1562 1570 418 809 796 757 429 817 425 814 762 765 759 802 799 803 0\n1571 d 802 799 803 0\n1572 -7 -17 -50 -53 -54 -289 -304 0 1112 1115 1116 1452 1047 809 796 757 816 815 801 804 798 760 764 0\n1572 d 764 0\n1573 339 -5 -18 -32 0 1085 1086 1088 1094 1098 1106 1112 1116 1121 1122 1452 1047 1048 1534 1535 1562 1563 1568 893 575 886 535 418 525 897 888 889 877 1451 926 872 883 878 1036 582 578 446 680 563 1569 523 533 527 685 689 678 1571 812 422 428 424 412 763 1572 755 807 767 818 759 814 409 451 413 406 443 455 0\n1573 d 1451 926 582 1569 1571 1572 455 0\n1574 -39 -15 -18 -23 192 303 0 1085 1086 1089 1116 812 448 1534 1535 1562 1563 408 418 422 428 424 412 461 818 814 416 404 464 458 465 0\n1574 d 461 818 416 464 458 465 0\n1575 7 -15 -17 -18 -23 289 0 1112 807 755 766 760 447 1574 733 811 1570 0\n1575 d 755 766 760 1574 0\n1576 39 -23 -24 -53 -180 183 -192 -303 0 1085 1086 1088 1116 811 421 429 425 411 415 404 445 817 452 814 451 0\n1576 d 421 817 452 814 451 0\n1577 -50 -5 -18 -32 0 1085 1086 1088 1094 1097 1112 1116 1121 1122 1124 1125 1452 1047 523 1534 1535 1562 1563 1568 893 533 886 418 525 527 897 916 888 889 877 1573 924 874 881 880 761 917 922 912 562 929 933 932 567 570 563 1575 757 765 759 409 448 809 1576 422 428 424 812 412 816 815 450 454 413 406 443 0\n1577 d 1573 929 933 1575 809 1576 812 412 816 413 443 0\n1578 -5 -18 -32 0 1054 1061 1066 1067 1076 1084 1085 1086 1088 1094 1103 1111 1112 1121 1122 1131 1133 1134 1452 1047 1048 893 1535 1562 1563 1568 886 1003 418 525 897 888 877 1577 171 288 405 522 639 756 873 531 883 529 878 410 449 644 1036 415 649 409 643 96 759 291 1032 767 299 1040 1028 1029 1043 1052 1045 656 1374 763 398 424 749 428 422 733 811 1570 447 453 445 391 402 396 5 1013 1009 295 98 176 102 181 94 175 1 160 10 7 165 169 158 744 752 746 0\n1578 d 1577 763 447 1013 746 0\n1579 -32 -18 0 1094 1097 1098 1107 1124 1452 1048 1534 1535 1568 698 525 916 1578 521 560 573 531 529 566 571 565 693 576 702 585 690 581 918 931 922 912 1456 679 0\n1579 d 1578 1456 679 0\n1580 53 -14 -24 32 215 232 -336 0 1094 1098 1103 1121 1124 1131 1133 1452 1047 1048 1029 914 879 528 530 1562 525 1003 912 922 917 918 1036 581 1040 585 1032 573 643 523 639 873 649 883 645 877 1010 1005 1014 0\n1580 d 912 922 0\n1581 -5 -18 0 1085 1086 1094 1095 1103 1113 1115 1121 1131 1133 1134 1452 1047 1048 1534 1535 1562 1563 1579 1003 769 535 418 879 541 528 545 539 577 1568 525 533 523 639 873 883 877 771 1005 780 1374 1014 776 656 1010 411 424 645 428 649 422 643 733 916 405 415 409 1045 1052 1043 1028 811 1032 1040 1036 800 1570 1580 796 804 798 0\n1581 d 1568 916 405 1045 811 1032 1570 1580 798 0\n1582 -18 0 1095 1098 1534 1535 1562 535 1563 1579 541 545 539 1581 573 577 585 581 918 931 1453 0\n1582 d 1534 1535 1562 1563 1579 1581 577 581 1453 0\n1583 -54 -41 -53 97 121 123 280 0 1054 1061 1064 1070 1110 1115 1116 1133 1134 1452 1047 1048 1582 797 810 1031 1044 1052 1043 224 1028 131 1040 142 1036 136 4 209 220 214 95 800 804 796 729 807 741 819 737 815 8 99 10 102 1 94 0\n1583 d 209 800 0\n1584 -53 32 121 123 192 215 316 335 0 1054 1061 1084 1085 1088 1094 1110 1113 1115 1116 1118 1119 1121 1452 1047 1582 797 810 913 879 528 530 872 846 833 525 524 883 858 877 854 771 138 840 844 838 732 1583 808 819 815 99 450 801 453 804 445 391 404 796 729 768 741 780 737 776 8 398 411 402 415 396 409 5 10 1 94 102 96 0\n1584 d 797 840 801 453 804 445 796 96 0\n1585 -55 5 7 8 17 28 32 33 38 54 0 1055 1056 1057 1058 1059 1060 1063 1064 1067 1070 1072 1078 1079 1080 1081 1084 1086 1091 1093 1094 1095 1097 1099 1102 1103 1105 1106 1107 1113 1116 1118 1119 1124 1126 1128 1131 1132 1133 1452 1047 1048 1582 810 914 1018 1031 57 846 833 482 508 521 534 560 768 807 1 2 541 528 515 177 216 567 918 21 34 223 340 771 1005 519 530 545 780 819 571 921 525 524 539 776 815 565 513 850 47 60 398 424 86 446 693 667 680 122 858 63 1584 854 55 210 327 678 1029 125 138 489 171 639 220 689 1040 493 181 214 685 1036 487 175 82 342 316 329 644 839 355 43 69 89 351 338 649 844 50 81 347 334 643 838 42 314 665 1016 72 966 392 626 325 676 1027 76 402 321 672 1023 68 396 241 358 631 943 1003 418 362 636 1014 428 354 630 1010 422 18 24 16 691 702 698 128 589 940 592 1374 239 245 237 31 132 142 136 120 947 596 656 37 939 963 975 971 588 29 1135 0\n1585 d 18 691 128 589 940 592 1374 239 31 132 120 947 596 656 37 939 588 29 1135 0\n1586 -56 -14 -41 97 103 177 0 1064 1084 4 5 136 396 142 402 131 392 159 0\n1587 -4 56 152 164 187 260 0 1054 1078 1081 1105 1452 1048 432 314 665 325 676 321 672 7 358 10 2 362 354 0\n1587 d 432 362 354 0\n1588 7 5 17 32 33 54 0 1054 1060 1066 1070 1079 1085 1086 1087 1091 1093 1094 1095 1097 1106 1110 1113 1116 1117 1124 1132 1452 1047 1048 1582 810 914 1018 729 768 807 223 541 528 515 164 482 508 521 534 560 216 567 918 771 780 819 519 530 545 571 921 776 815 525 524 539 398 411 424 86 437 565 513 850 446 667 680 161 824 1584 167 210 327 678 220 689 214 685 316 329 488 338 493 334 487 137 1586 433 82 355 440 89 1587 404 417 428 422 733 741 737 8 10 1 2 415 81 1016 1027 1023 826 830 822 409 1585 0\n1588 d 433 82 355 440 89 1587 404 417 415 81 409 1585 0\n1589 17 5 32 33 54 0 1054 1066 1070 1078 1079 1084 1093 1094 1095 1097 1105 1108 1111 1114 1116 1124 1132 1452 1047 1048 1582 784 810 914 1018 223 808 745 541 528 515 164 216 567 918 508 521 534 560 819 571 921 519 530 545 815 525 524 539 565 513 850 446 667 161 1584 167 210 327 220 214 316 329 338 334 137 1588 788 791 783 314 665 1016 325 676 1027 321 672 1023 7 397 709 748 1586 752 10 744 2 392 402 396 705 707 713 0\n1589 d 784 1588 788 791 783 705 707 713 0\n1590 -8 -14 -41 97 103 152 260 308 331 0 1054 1078 1105 1117 1132 1452 1048 1582 1018 900 314 665 1016 325 676 1027 321 672 1023 7 397 826 1586 830 10 822 2 0\n1591 -55 -54 88 127 160 0 1062 1080 1452 1048 1 2 107 237 115 339 351 347 111 0\n1591 d 107 237 115 339 111 0\n1592 33 5 32 0 1054 1064 1066 1070 1071 1072 1074 1078 1079 1093 1094 1095 1097 1110 1118 1121 1123 1124 1128 1133 1134 1452 1047 1048 1582 901 914 1031 1044 1052 216 229 567 905 918 508 521 534 560 879 541 528 515 164 571 908 921 519 530 545 525 524 565 539 513 667 850 161 824 167 446 226 232 1584 327 1029 1040 1036 839 210 220 214 342 316 329 338 334 137 108 1590 872 833 883 844 877 838 732 966 1589 1043 963 975 971 224 131 142 136 4 242 268 264 238 245 271 1591 10 7 8 321 737 325 741 313 730 263 0\n1592 d 446 226 232 1584 210 220 214 108 1590 1589 224 242 268 264 238 245 271 1591 263 0\n1593 5 32 0 1054 1078 1084 1093 1094 1096 1102 1117 1120 1123 1125 1132 1134 1452 1047 1048 1582 901 927 1018 1044 1052 508 521 547 866 528 515 519 530 524 513 551 824 863 869 1592 932 936 924 925 861 1043 392 626 1015 1027 1023 826 904 830 908 822 900 2 314 559 555 397 631 402 396 5 10 7 321 325 317 636 630 0\n1593 d 1592 559 555 636 630 0\n1595 41 -97 109 217 0 1067 1071 1079 1094 1097 1119 1121 1125 1452 1047 1048 1582 927 174 525 564 876 137 138 180 530 178 334 854 521 522 879 172 882 222 874 924 846 936 858 932 850 229 567 233 570 227 562 329 327 338 0\n1596 -14 -5 -20 -31 -41 55 109 213 217 221 364 0 1067 1076 1077 1079 1094 1095 1103 1119 1124 1125 1133 1134 1452 1047 1048 1582 914 927 1031 1044 1052 526 334 854 533 523 171 181 175 290 288 639 303 299 295 645 307 649 310 643 330 338 327 326 302 535 545 539 850 858 846 913 921 917 918 1036 932 1040 936 1028 925 1043 0\n1596 d 288 639 303 299 295 307 649 310 643 326 302 0\n1597 17 -5 -20 -31 -41 55 109 213 217 221 325 0 1094 1095 1118 1119 1121 1130 1131 1133 1452 1047 1048 1582 1031 1005 992 875 854 882 1596 524 537 530 544 522 536 874 1003 846 833 1014 858 1010 849 996 838 999 844 991 839 1028 1036 1040 0\n1597 d 1596 0\n1598 -97 32 55 0 1054 1063 1086 1090 1092 1093 1094 1095 1102 1105 1111 1119 1120 1121 1129 1452 1047 1048 138 879 866 541 528 515 177 1593 854 137 1595 1597 877 883 873 523 533 526 420 511 537 628 518 544 510 536 626 743 860 977 418 637 870 864 122 473 1269 499 850 858 429 847 497 505 501 425 749 753 747 5 10 7 126 130 119 471 479 475 672 633 645 983 1554 987 664 981 676 668 0\n1598 d 137 1595 1597 1269 429 847 501 425 0\n1599 35 -5 14 -17 55 217 224 283 355 0 1054 1078 1096 1105 1111 1129 1132 1452 1048 1582 1018 645 1554 664 983 987 981 317 668 676 672 553 557 549 314 1016 325 1027 321 1023 7 748 10 753 5 747 0\n1599 d 983 0\n1600 -17 -5 14 55 139 217 249 283 320 355 0 1054 1078 1096 1111 1129 1132 1452 1048 1582 1018 864 551 1599 633 553 557 549 314 1016 1027 1023 982 987 981 317 325 321 7 10 5 748 747 753 0\n1600 d 1599 633 748 747 753 0\n1601 14 -5 -41 55 97 109 213 217 221 321 325 0 1054 1057 1064 1067 1093 1094 1095 1102 1110 1112 1113 1118 1120 1121 1130 1131 1133 1452 1047 1048 1582 1031 511 524 537 628 518 530 544 510 522 536 41 275 626 743 860 977 1003 769 637 870 1600 758 771 1005 992 875 780 1014 882 776 1010 874 47 833 51 762 765 757 729 996 999 991 1028 1040 1036 839 844 838 732 741 737 8 10 4 5 136 45 142 131 172 180 173 0\n1601 d 762 996 173 0\n1602 -56 -14 -41 97 103 111 292 0 1064 1113 1452 1047 4 1586 398 776 780 769 185 136 131 142 0\n1602 d 1586 136 131 142 0\n1603 51 -5 -14 56 -57 213 221 284 292 0 1063 1086 1092 1093 1095 1110 1111 1113 1117 1119 1123 1125 1132 1134 1452 1047 1048 1582 901 927 1018 1044 1052 769 535 7 8 780 545 737 776 539 499 850 418 424 749 428 752 422 733 741 729 730 497 505 502 854 858 846 744 509 519 513 824 126 122 130 119 822 830 826 1023 1027 1015 1016 1043 900 925 908 936 905 932 0\n1603 d 418 424 749 428 752 422 733 730 744 126 122 130 119 0\n1604 -41 32 55 0 1054 1066 1067 1068 1071 1078 1094 1096 1097 1098 1118 1121 1122 1125 1133 1134 1452 1047 1048 1582 927 1031 1044 1052 892 879 866 541 528 515 190 177 164 1593 1598 1601 526 533 523 171 873 181 883 175 877 160 186 771 888 167 193 895 1602 10 7 321 745 1603 887 536 924 833 936 932 216 229 554 567 580 185 222 233 1423 227 316 325 314 549 557 550 565 578 571 584 561 574 1043 1028 1040 1036 839 844 838 732 1583 0\n1604 d 1598 1601 745 1603 185 1423 1583 0\n1605 17 -5 -14 -50 56 -57 112 124 213 221 327 361 0 1054 1076 1078 1079 1097 1110 1112 1121 1122 1125 1126 1127 1130 1132 1133 1452 1047 1048 1582 927 1018 1031 758 888 992 875 7 8 12 897 999 321 737 893 991 879 1604 937 950 1015 1028 882 564 1027 1040 874 1023 1036 924 943 761 956 936 948 765 961 932 757 567 729 570 741 562 732 327 955 942 291 330 317 338 325 334 313 293 289 297 0\n1606 56 -5 -14 -50 55 112 124 213 221 225 320 327 361 0 1054 1078 1093 1096 1129 1132 1452 1048 1582 1018 10 7 321 1605 864 512 551 518 557 510 549 977 314 1016 325 1027 317 1023 981 982 987 0\n1606 d 1605 0\n1607 -17 -5 -37 213 225 320 0 1084 1087 1090 1093 1096 1097 1102 1105 1124 1125 1129 1132 1133 1134 1452 1047 1048 1582 914 927 1018 1031 1044 1052 864 473 512 551 518 557 510 549 275 392 626 743 977 431 665 1016 1027 1023 982 987 981 629 668 637 676 672 436 475 441 479 435 471 2 397 402 396 1600 527 528 1552 678 562 563 570 567 932 936 924 925 913 1043 921 1028 917 1040 1036 0\n1607 d 397 563 0\n1608 -14 -5 -50 55 91 112 124 213 221 225 289 315 320 327 361 0 1063 1084 1093 1108 1112 1113 1119 1130 1132 1452 1047 1048 1582 1018 1606 4 5 396 1607 758 771 992 765 999 757 991 703 768 1015 780 1027 776 1023 709 714 708 849 858 854 125 129 123 512 518 510 392 398 402 0\n1608 d 1606 396 1607 398 402 0\n1609 -56 14 17 32 41 0 1055 1056 1057 1058 1060 1063 1065 1067 1072 1073 1074 1076 1078 1079 1080 1081 1085 1087 1090 1091 1092 1093 1094 1095 1096 1097 1098 1105 1106 1107 1108 1110 1112 1113 1116 1119 1121 1125 1128 1130 1131 1132 1133 1452 1047 1048 1582 810 927 1018 1031 4 5 758 771 1005 992 875 879 541 528 515 177 1593 511 524 537 174 486 564 882 518 530 544 180 510 522 536 874 172 1003 769 924 846 118 144 1014 780 936 1010 776 932 294 47 60 554 567 580 570 562 327 678 1029 1040 1036 761 995 765 999 757 991 729 807 1015 819 1027 815 1023 407 41 645 1554 664 411 414 406 430 51 703 963 86 437 441 435 550 576 667 680 557 583 676 689 549 575 672 685 340 475 709 690 352 45 56 63 55 693 80 314 358 488 714 290 297 289 14 27 702 90 363 492 708 732 849 741 858 737 854 21 125 151 129 155 123 149 473 479 471 235 248 261 25 698 84 342 351 347 357 484 966 34 502 499 19 316 325 321 329 338 334 267 975 38 505 241 254 272 971 32 497 246 259 266 240 253 1137 0\n1609 d 407 41 645 411 51 703 963 86 437 709 690 352 45 693 80 314 358 488 714 290 14 27 702 90 363 492 708 235 248 261 25 698 84 357 484 966 34 502 499 19 316 329 267 975 38 505 241 254 272 971 32 497 246 259 266 240 253 1137 0\n1610 55 32 0 1054 1067 1068 1071 1076 1078 1093 1094 1095 1097 1102 1110 1112 1120 1121 1125 1126 1127 1130 1131 1132 1133 1452 1047 1048 1582 927 1018 1031 879 866 541 528 515 190 177 1593 1604 174 525 564 876 180 530 882 522 874 172 885 924 859 846 118 183 222 936 870 194 932 229 554 567 233 570 562 1029 1040 1036 761 995 1608 511 537 628 518 544 510 536 275 743 977 956 626 637 1600 758 1005 765 757 1003 992 1609 10 7 1014 729 999 8 321 1010 991 1015 1027 1023 737 294 937 950 943 741 948 961 732 942 955 291 297 289 317 313 325 0\n1610 d 1604 1608 956 626 1003 992 1609 1014 729 999 8 321 1010 991 737 294 937 950 943 741 948 961 732 942 955 317 313 325 0\n1611 14 -1 -5 105 113 -199 213 217 221 292 323 0 1058 1066 1068 1090 1093 1094 1095 1113 1119 1452 1047 511 537 524 518 530 510 522 158 874 55 168 846 544 536 769 780 776 60 63 184 194 56 162 188 473 850 479 858 476 854 0\n1611 d 544 536 769 184 56 0\n1612 -50 -1 -5 -14 105 109 113 -199 217 288 292 323 0 1057 1058 1066 1067 1088 1090 1093 1094 1096 1097 1105 1112 1113 1116 1125 1133 1452 1047 1048 1582 810 927 1031 874 523 55 924 533 936 526 932 174 564 554 567 180 570 172 562 157 444 1029 1040 1036 761 765 757 168 768 807 819 815 780 450 454 776 47 60 63 57 448 550 667 557 549 665 676 672 475 514 479 473 513 519 509 42 50 43 162 0\n1612 d 168 768 807 780 450 776 47 60 162 0\n1613 -316 -1 -14 -41 76 221 289 327 0 1059 1071 1080 1095 1118 1125 1133 1134 1452 1047 1048 1582 927 1031 1044 1052 849 850 838 539 545 535 887 924 936 932 229 68 833 76 844 72 347 839 1036 1040 1028 1043 223 340 233 351 227 342 0\n1613 d 849 850 838 539 545 535 887 68 833 76 844 72 839 0\n1614 31 -14 -41 -55 68 103 111 -199 213 292 0 1054 1055 1057 1063 1090 1091 1093 1 125 138 476 479 473 513 519 509 489 1602 472 42 159 12 487 50 118 493 46 129 483 9 123 16 21 17 24 0\n1614 d 125 138 476 489 1602 472 42 159 12 487 50 118 493 46 129 483 9 123 16 21 17 24 0\n1615 17 32 0 1066 1067 1068 1093 1094 1112 1117 1119 1120 1121 1122 1123 1125 1132 1134 1452 1047 1048 1582 901 927 1018 1044 1052 771 862 888 875 892 879 866 528 515 1610 1593 869 882 1 2 471 758 541 190 177 164 895 1611 1612 522 530 525 171 756 181 767 175 160 43 69 186 167 1613 193 1614 854 858 846 861 822 509 519 513 824 830 826 1023 1027 1015 1016 1043 900 925 908 936 905 932 0\n1615 d 758 541 190 177 164 895 1611 1612 171 756 181 767 175 43 69 186 167 1613 193 1614 854 858 846 0\n1616 -41 -5 -14 -17 217 325 0 1094 1121 877 526 883 533 873 523 0\n1616 d 533 873 523 0\n1617 8 -17 -199 321 329 0 1090 1093 1096 1105 1120 1125 1129 1132 1452 1047 1048 1582 927 1018 924 859 893 936 870 515 1593 932 864 554 473 512 479 518 475 510 672 977 551 557 549 665 1016 676 1027 668 1023 981 982 987 0\n1617 d 551 0\n1618 41 -8 217 325 0 1094 1121 525 876 530 882 522 874 0\n1619 32 0 1093 1117 1120 1123 1125 1132 1134 1452 1047 1048 1582 901 927 1018 1044 1052 892 879 866 528 515 1615 1610 2 1593 471 1617 1618 822 1616 511 518 510 860 870 864 824 830 826 1023 1027 1015 1016 1043 900 925 908 936 905 932 0\n1619 d 892 879 866 528 515 1615 1610 1593 1617 0\n1620 -17 -8 14 -41 217 0 1090 1093 1094 1096 1097 1102 1105 1120 1121 1124 1132 1452 1048 1582 914 1018 1619 877 524 529 530 566 644 521 522 874 511 1554 625 664 628 637 881 880 917 921 913 561 571 565 550 667 676 672 475 514 553 518 557 510 549 275 743 977 1016 1027 1023 865 860 870 864 1600 473 2 479 471 0\n1620 d 511 1554 628 881 860 0\n1621 217 -8 14 -41 0 1094 1121 1124 1125 1133 1134 1452 1047 1048 1582 914 927 1031 1044 1052 524 530 522 874 1620 875 882 878 1036 1040 1028 1029 1043 913 925 921 936 918 932 0\n1621 d 1620 0\n1622 -5 -8 14 -23 -51 215 292 324 364 0 1054 1066 1087 1090 1096 1106 1120 1123 1124 1131 1132 1133 1452 1048 1582 901 914 1018 1031 1619 685 1464 1009 1012 1004 1015 1028 1027 1040 1023 1036 865 904 917 908 921 900 913 548 678 689 1552 680 862 869 861 158 509 1154 436 475 553 558 552 161 473 169 479 165 471 7 2 10 5 435 441 431 0\n1622 d 1464 431 0\n1623 17 -8 14 -23 215 0 1054 1066 1086 1087 1095 1096 1104 1106 1117 1120 1122 1131 1132 1452 1047 1048 1582 1018 1619 893 862 888 875 537 654 685 897 771 1005 420 886 1622 508 534 546 542 657 661 547 1154 423 653 436 553 558 427 638 677 689 680 552 161 824 419 1229 430 1009 441 1012 435 1004 1015 1027 1023 826 865 830 869 822 861 2 158 169 165 7 10 5 0\n1623 d 771 1005 420 886 1622 547 1154 423 653 436 553 427 638 677 419 1229 430 1009 441 1012 435 1004 5 0\n1626 -5 -8 14 -23 215 -324 0 1124 1125 1133 1134 1452 1047 1048 1582 914 927 1031 1044 1052 1619 875 1552 678 913 921 917 918 1036 932 1040 936 1028 925 1043 0\n1627 -263 5 -8 216 232 255 0 1124 1125 1133 1134 1452 1047 1048 1582 914 927 1031 1044 1052 678 913 921 917 918 1036 932 1040 936 1028 925 1043 0\n1628 14 -8 -41 0 1094 1095 1097 1098 1104 1106 1125 1130 1133 1134 1452 1047 1048 1582 927 1031 1044 1052 1619 1621 527 685 537 654 524 532 1623 877 1626 560 573 534 546 542 579 584 657 661 1627 689 680 681 565 994 571 567 932 936 925 1043 989 1028 1000 1040 995 1036 0\n1628 d 1621 537 654 524 1626 534 546 542 579 657 661 1627 0\n1629 -33 -14 15 -41 215 233 0 1093 1098 1105 1120 1123 1125 1132 1134 1452 1047 1048 1582 901 927 1018 1044 1052 1619 932 576 667 936 583 924 925 1043 1015 1027 1023 826 865 904 908 900 665 676 672 514 575 508 519 513 863 869 861 158 392 1230 0\n1629 d 575 0\n1630 5 -8 -41 0 1093 1094 1097 1098 1105 1120 1123 1132 1452 1048 1582 901 1018 1619 521 573 1628 508 560 526 531 529 566 571 565 576 667 585 1629 905 908 900 665 1016 676 1027 672 1023 514 826 865 519 513 863 869 861 158 392 1230 0\n1630 d 508 560 526 585 1629 863 0\n1631 33 -8 -41 0 1093 1097 1105 1106 1120 1123 1124 1132 1133 1452 1048 1582 901 914 1018 1031 1619 567 905 918 1628 1630 908 921 900 913 665 1016 561 678 1029 1027 571 1040 1023 565 1036 826 865 667 680 878 676 689 672 685 514 527 1616 862 869 861 158 392 509 1230 519 513 0\n1632 15 -8 -41 0 1093 1105 1106 1120 1123 1124 1125 1132 1133 1134 1452 1047 1048 1582 901 914 927 1018 1031 1044 1052 1619 667 680 1628 1630 1631 932 936 925 1043 1015 1028 1027 1040 1023 1036 826 865 878 917 921 913 678 689 685 527 904 908 900 665 676 672 514 1616 862 869 861 158 392 509 519 1230 513 0\n1632 d 904 1616 519 1230 513 0\n1633 -8 -41 0 1094 1097 1106 1121 1124 1125 1130 1133 1134 1452 1047 1048 1582 914 927 1031 1044 1052 1619 1628 1630 1632 1631 932 1555 936 925 1043 989 1028 1040 1036 878 917 995 921 1000 913 678 565 561 571 566 685 529 689 681 994 531 522 874 882 875 0\n1633 d 1628 1630 1632 1631 565 561 571 531 875 0\n1634 -41 0 1054 1061 1065 1066 1068 1070 1071 1080 1116 1121 1122 1125 1133 1134 1452 1047 1048 1582 810 927 1031 1044 1052 1619 893 1633 885 924 872 897 936 888 889 932 216 229 877 883 878 1036 1040 1028 1029 1043 223 233 227 95 340 808 342 212 219 211 144 157 351 819 183 347 815 150 155 149 4 189 99 102 94 1 10 7 165 169 194 160 188 0\n1634 d 810 1633 877 883 223 340 808 342 212 351 819 183 347 815 150 189 99 194 160 188 0\n1635 -23 -42 119 125 227 264 0 1054 1061 1065 1066 1067 1071 1091 1106 1120 1121 1122 1124 1132 1133 1452 1047 1048 1582 914 1018 1031 1619 893 1634 174 486 525 564 876 685 689 678 562 1385 918 921 913 885 872 859 897 884 888 880 211 157 482 1034 144 170 222 494 1038 182 233 490 1030 1015 1027 1023 865 870 864 178 227 151 161 98 95 155 169 102 149 165 94 1 4 7 10 0\n1635 d 486 211 482 1034 144 170 222 494 1038 182 233 490 1030 178 227 151 161 98 95 155 169 102 149 165 94 4 7 10 0\n1636 8 -17 119 125 223 225 227 231 260 264 0 1090 1093 1094 1105 1120 1122 1132 1452 1047 1048 1582 1018 1619 893 1634 525 885 859 897 889 1635 527 530 521 549 1016 1027 1023 865 870 864 512 665 676 672 514 518 473 475 631 510 158 392 479 275 743 977 471 2 1600 1149 0\n1636 d 1635 549 665 473 475 631 510 479 275 743 977 471 0\n1637 15 -17 119 125 225 227 233 335 0 1096 1098 1106 1133 1452 1048 1582 1031 1634 680 550 576 667 557 583 1636 913 678 1029 689 1040 685 1036 527 878 1618 0\n1637 d 550 576 667 557 583 1636 0\n1638 -8 -15 225 331 339 0 1094 1096 1106 1117 1120 1121 1124 1125 1130 1132 1133 1452 1047 1048 1582 914 927 1018 1031 1619 1634 525 876 936 932 918 921 913 678 1029 1040 1036 878 995 1618 527 532 685 689 681 900 882 548 1016 1027 1023 865 874 558 826 990 1000 994 1623 552 862 824 869 830 861 822 158 392 509 1149 2 0\n1638 d 900 882 548 1016 874 558 826 990 552 862 824 869 830 861 822 158 392 509 2 0\n1639 33 -17 0 1058 1067 1070 1076 1079 1085 1088 1093 1094 1097 1098 1102 1103 1105 1106 1112 1120 1121 1122 1123 1124 1125 1129 1130 1132 1134 1452 1047 1048 1582 901 914 927 1018 1044 1052 1619 893 1634 174 213 525 564 876 554 905 918 931 908 921 934 216 229 567 570 580 219 1637 1638 885 897 872 859 889 884 578 880 584 761 995 573 562 678 574 1043 327 444 976 989 1015 1000 1027 994 1023 291 330 642 681 689 685 527 530 865 982 338 410 449 644 522 870 987 334 454 648 864 981 59 176 293 448 640 512 629 668 180 297 57 408 759 625 664 172 289 63 414 765 637 676 157 274 55 406 757 672 1 391 742 514 1600 518 1149 0\n1639 d 1018 174 213 216 229 567 580 219 1637 872 859 889 884 578 880 584 761 995 573 574 327 444 976 989 1015 1000 1027 994 1023 291 330 642 681 865 982 338 410 449 644 522 870 987 334 454 648 864 981 59 176 293 448 640 512 629 668 180 297 57 408 759 625 664 172 289 63 414 765 637 676 157 274 55 406 757 672 1 391 742 514 1600 518 1149 0\n1640 -17 0 1094 1124 1125 1133 1134 1452 1047 1048 1582 914 927 1031 1044 1052 1619 1634 525 564 876 1639 1385 932 936 924 1555 925 1545 530 527 1043 1552 678 913 921 1028 1040 1036 917 0\n1640 d 1044 1052 876 1639 932 936 924 925 1545 1043 1552 1028 917 0\n1641 -33 -14 0 1122 1452 1047 1619 893 1634 525 564 1640 888 897 885 1385 1555 0\n1641 d 1385 1555 0\n1642 -23 0 1094 1106 1122 1123 1124 1125 1452 1047 1048 1582 901 914 927 1619 893 1634 525 1640 888 897 885 685 529 532 1623 1641 554 905 918 931 908 921 934 1638 913 680 678 689 0\n1642 d 901 914 927 685 529 532 1623 1641 554 905 918 931 908 921 934 1638 913 680 678 689 0\n1644 0 1094 1097 1122 1133 1452 1047 1048 1582 1031 1619 893 1634 525 564 1640 888 897 885 1642 527 566 1618 530 570 878 521 1036 562 1040 1029 0\n"

/-- The concrete CNF certified by `completeClassification`. -/
noncomputable abbrev classificationCNF : Sat.Fmla :=
  completeClassification.formula

/-- Its kernel-generated proof of the empty clause. -/
theorem classificationCNF_proof :
    classificationCNF.proof Sat.Clause.nil :=
  completeClassification.formulaProof

/- The committed DIMACS file is exactly the CNF reconstructed in Lean. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem classificationCNF_eq :
    classificationCNF =
      QuantumLean.FourVertexCNF.buildClassificationFmla := by
  letI : DecidableEq Sat.Literal :=
    QuantumLean.FourVertexCNF.literalDecEq
  letI : DecidableEq Sat.Clause :=
    QuantumLean.FourVertexCNF.clauseDecEq
  decide

-- `sameMatchingBranchUnsat` is archived in `Certificates/FourVertex/`.
-- The direct classification certificate is sufficient for the final theorem.

-- `twoEqualMatchingBranchUnsat` is archived in `Certificates/FourVertex/`.
-- The direct classification certificate is sufficient for the final theorem.

-- `distinctMatchingBranchUnique` is archived in `Certificates/FourVertex/`.
-- The direct classification certificate is sufficient for the final theorem.

end QuantumLean.FourVertexCertificates


/-! ## Inlined module: QuantumLean.FourVertex -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Classification of four-vertex solutions over `ZMod 2`

This module connects the small propositional certificate to the official
`EqSystemN 4 3` definition.  The result classifies every solution by one of
the six colourings of the one-factorisation of `K₄`.
-/

open MonochromaticQuantumGraph
open Sat

namespace QuantumLean.FourVertex

namespace CNF
export QuantumLean.FourVertexCNF
  (literalDecEq clauseDecEq pos neg and2Fmla parity3Fmla endpoints
    matchingEdges colour supportVar factorVar termVar activationVar target
    permutations canonicalOnes exclusionClause structuredExclusionClause
    structuredEquationFmla structuredClassificationFmla buildClassificationFmla
    structuredClassificationFmla_eq)
end CNF

namespace Certificates
export QuantumLean.FourVertexCertificates
  (classificationCNF classificationCNF_proof classificationCNF_eq)
end Certificates

theorem satisfies_and2 (v : Sat.Valuation) (output a b : Nat)
    (h : v output ↔ v a ∧ v b) :
    v.satisfies_fmla (CNF.and2Fmla output a b) := by
  constructor
  intro clause hClause
  simp only [CNF.and2Fmla, List.mem_cons, List.not_mem_nil, or_false] at hClause
  cases hClause with
  | head =>
      simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.neg, CNF.pos]
      tauto
  | tail _ hClause =>
      cases hClause with
      | head =>
          simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.neg, CNF.pos]
          tauto
      | tail _ hClause =>
          cases hClause with
          | head =>
              simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.neg, CNF.pos]
              tauto
          | tail _ hClause => nomatch hClause

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (QuantumLean.zmod2_eq_one_of_ne_zero x hx)

theorem zmod2_product_eq_one_iff (x y : ZMod 2) :
    x * y = 1 ↔ x = 1 ∧ y = 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx := QuantumLean.zmod2_eq_one_of_ne_zero x hx
    simp [hx]

theorem satisfies_parity3 (v : Sat.Valuation)
    (activation x y z : Nat) (a b c : ZMod 2) (target : Bool)
    (hx : v x ↔ a = 1) (hy : v y ↔ b = 1) (hz : v z ↔ c = 1)
    (hSum : a + b + c = if target then 1 else 0) :
    v.satisfies_fmla (CNF.parity3Fmla activation x y z target) := by
  constructor
  intro clause hClause
  rcases zmod2_eq_zero_or_one a with ha | ha <;> subst a <;>
    rcases zmod2_eq_zero_or_one b with hb | hb <;> subst b <;>
    rcases zmod2_eq_zero_or_one c with hc | hc <;> subst c <;>
    cases target <;>
    simp only [Bool.false_eq_true, if_false, if_true, zero_add, add_zero,
      CharTwo.add_self_eq_zero] at hSum <;>
    try {simp at hSum} <;>
    simp only [CNF.parity3Fmla, Bool.false_eq_true, if_false, if_true,
      List.mem_cons, List.not_mem_nil, or_false] at hClause
  all_goals
    simp only [zero_ne_one, iff_false, iff_true] at hx hy hz
    cases hClause with
    | head =>
        simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.pos, CNF.neg]
        tauto
    | tail _ hClause =>
        cases hClause with
        | head =>
            simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.pos, CNF.neg]
            tauto
        | tail _ hClause =>
            cases hClause with
            | head =>
                simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.pos, CNF.neg]
                tauto
            | tail _ hClause =>
                cases hClause with
                | head =>
                    simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.pos, CNF.neg]
                    tauto
                | tail _ hClause => nomatch hClause

def fin3 (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩
def fin4 (n : Nat) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

def endpoint (edge : Nat) : Fin 4 × Fin 4 :=
  let pair := CNF.endpoints.getD edge (0, 1)
  (fin4 pair.1, fin4 pair.2)

def physicalValue (W : WeightsN 4 3 (ZMod 2)) (variableIndex : Nat) : ZMod 2 :=
  let edge := variableIndex / 9
  let left := variableIndex % 9 / 3
  let right := variableIndex % 3
  let pair := endpoint edge
  W (mkEdge pair.1 pair.2 (fin3 left) (fin3 right))

def factorValue (W : WeightsN 4 3 (ZMod 2))
    (coloring matching factor : Nat) : ZMod 2 :=
  physicalValue W (CNF.factorVar coloring matching factor)

def termValue (W : WeightsN 4 3 (ZMod 2))
    (coloring matching : Nat) : ZMod 2 :=
  factorValue W coloring matching 0 *
    factorValue W coloring matching 1

def termProp (W : WeightsN 4 3 (ZMod 2))
    (coloring matching : Nat) : Prop :=
  factorValue W coloring matching 0 = 1 ∧
    factorValue W coloring matching 1 = 1

def semanticAssignment (W : WeightsN 4 3 (ZMod 2)) : Sat.Valuation :=
  fun variableIndex =>
    if variableIndex < 54 then
      physicalValue W variableIndex = 1
    else if variableIndex < 378 then
      let offset := variableIndex - 54
      if offset % 4 < 3 then
        termProp W (offset / 4) (offset % 4)
      else
        True
    else
      False

theorem factorVar_lt (coloring : Fin 81) (matching : Fin 3) (factor : Fin 2) :
    CNF.factorVar coloring matching factor < 54 := by
  fin_cases coloring <;> fin_cases matching <;> fin_cases factor <;> decide

@[simp]
theorem semanticAssignment_factorVar
    (W : WeightsN 4 3 (ZMod 2))
    (coloring : Fin 81) (matching : Fin 3) (factor : Fin 2) :
    semanticAssignment W (CNF.factorVar coloring matching factor) ↔
      factorValue W coloring matching factor = 1 := by
  simp [semanticAssignment, factorVar_lt, factorValue]

@[simp]
theorem semanticAssignment_termVar
    (W : WeightsN 4 3 (ZMod 2))
    (coloring : Fin 81) (matching : Fin 3) :
    semanticAssignment W (CNF.termVar coloring matching) ↔
      termProp W coloring matching := by
  have hColor : coloring.val < 81 := coloring.isLt
  have hMatching : matching.val < 3 := matching.isLt
  simp only [semanticAssignment, CNF.termVar]
  have hFirst : ¬(54 + 4 * coloring.val + matching.val < 54) := by
    omega
  have hSecond : 54 + 4 * coloring.val + matching.val < 378 := by
    omega
  have hOffset : 54 + 4 * coloring.val + matching.val - 54 =
      4 * coloring.val + matching.val := by
    omega
  have hDiv : (4 * coloring.val + matching.val) / 4 = coloring.val := by
    omega
  have hMod : (4 * coloring.val + matching.val) % 4 = matching.val := by
    omega
  simp [hFirst, hSecond, hOffset, hDiv, hMod, hMatching]

set_option maxHeartbeats 0 in
@[simp]
theorem semanticAssignment_activationVar
    (W : WeightsN 4 3 (ZMod 2)) (coloring : Fin 81) :
    semanticAssignment W (CNF.activationVar coloring) := by
  have hColor : coloring.val < 81 := coloring.isLt
  unfold semanticAssignment CNF.activationVar
  have hFirst : ¬(54 + 4 * coloring.val + 3 < 54) := by
    omega
  have hSecond : 54 + 4 * coloring.val + 3 < 378 := by
    omega
  rw [if_neg hFirst, if_pos hSecond]
  have hOffset : 54 + 4 * coloring.val + 3 - 54 =
      4 * coloring.val + 3 := by
    omega
  have hMod : (4 * coloring.val + 3) % 4 = 3 := by
    omega
  rw [hOffset]
  dsimp only
  rw [hMod]
  norm_num

def decodedColoring (coloring : Nat) : Fin 4 → Fin 3 :=
  fun vertex => fin3 (CNF.colour coloring vertex)

theorem pmSumN_four_explicit
    (W : WeightsN 4 3 (ZMod 2)) (ι : Fin 4 → Fin 3) :
    pmSumN 4 3 W ι =
      W (mkEdge 0 1 (ι 0) (ι 1)) * W (mkEdge 2 3 (ι 2) (ι 3)) +
      W (mkEdge 0 2 (ι 0) (ι 2)) * W (mkEdge 1 3 (ι 1) (ι 3)) +
      W (mkEdge 0 3 (ι 0) (ι 3)) * W (mkEdge 1 2 (ι 1) (ι 2)) := by
  simp [pmSumN, pmSumList, pmSumListAux, vertices, mkEdge, add_assoc]

set_option maxHeartbeats 5000000 in
theorem pmSumN_four_eq_terms
    (W : WeightsN 4 3 (ZMod 2)) (coloring : Fin 81) :
    pmSumN 4 3 W (decodedColoring coloring) =
      termValue W coloring 0 +
      termValue W coloring 1 +
      termValue W coloring 2 := by
  rw [pmSumN_four_explicit]
  fin_cases coloring <;>
    simp [decodedColoring, termValue, factorValue, physicalValue, endpoint,
      fin3, fin4, CNF.factorVar, CNF.matchingEdges, CNF.endpoints,
      CNF.colour, CNF.supportVar]

theorem target_iff_allEqual (coloring : Fin 81) :
    CNF.target coloring = true ↔
      allEqual (decodedColoring coloring) := by
  fin_cases coloring <;>
    decide

theorem equationFmla_satisfied
    (W : WeightsN 4 3 (ZMod 2)) (hW : EqSystemN 4 3 W)
    (coloring : Fin 81) :
    (semanticAssignment W).satisfies_fmla
      (CNF.structuredEquationFmla coloring) := by
  have hAnd :
      (semanticAssignment W).satisfies_fmla
        ((List.range 3).flatMap fun matching =>
          CNF.and2Fmla
            (CNF.termVar coloring matching)
            (CNF.factorVar coloring matching 0)
            (CNF.factorVar coloring matching 1)) := by
    constructor
    intro clause hClause
    obtain ⟨matching, hMatching, hClause⟩ :=
      List.mem_flatMap.mp hClause
    have hm : matching < 3 := List.mem_range.mp hMatching
    let m : Fin 3 := ⟨matching, hm⟩
    apply (satisfies_and2
      (semanticAssignment W)
      (CNF.termVar coloring m)
      (CNF.factorVar coloring m 0)
      (CNF.factorVar coloring m 1) ?_).prop clause hClause
    exact (semanticAssignment_termVar W coloring m).trans <|
      Iff.and
        (semanticAssignment_factorVar W coloring m (0 : Fin 2)).symm
        (semanticAssignment_factorVar W coloring m (1 : Fin 2)).symm
  have hEquation := hW (decodedColoring coloring)
  rw [pmSumN_four_eq_terms W coloring] at hEquation
  have hRight :
      (if allEqual (decodedColoring coloring) then (1 : ZMod 2) else 0) =
        (if CNF.target coloring then 1 else 0) := by
    by_cases hTarget : CNF.target coloring = true
    · have hAll := (target_iff_allEqual coloring).mp hTarget
      simp [hTarget, hAll]
    · have hAll : ¬ allEqual (decodedColoring coloring) := by
        intro h
        exact hTarget ((target_iff_allEqual coloring).mpr h)
      have hFalse : CNF.target coloring = false :=
        Bool.eq_false_of_not_eq_true hTarget
      simp [hFalse, hAll]
  rw [hRight] at hEquation
  have hParity :=
    satisfies_parity3
      (semanticAssignment W)
      (CNF.activationVar coloring)
      (CNF.termVar coloring 0)
      (CNF.termVar coloring 1)
      (CNF.termVar coloring 2)
      (termValue W coloring 0)
      (termValue W coloring 1)
      (termValue W coloring 2)
      (CNF.target coloring)
      (by
        exact (semanticAssignment_termVar W coloring (0 : Fin 3)).trans <| by
          simpa [termProp, termValue] using
            (zmod2_product_eq_one_iff
              (factorValue W coloring 0 0)
              (factorValue W coloring 0 1)).symm)
      (by
        exact (semanticAssignment_termVar W coloring (1 : Fin 3)).trans <| by
          simpa [termProp, termValue] using
            (zmod2_product_eq_one_iff
              (factorValue W coloring 1 0)
              (factorValue W coloring 1 1)).symm)
      (by
        exact (semanticAssignment_termVar W coloring (2 : Fin 3)).trans <| by
          simpa [termProp, termValue] using
            (zmod2_product_eq_one_iff
              (factorValue W coloring 2 0)
              (factorValue W coloring 2 1)).symm)
      hEquation
  constructor
  intro clause hClause
  rw [CNF.structuredEquationFmla, List.mem_append] at hClause
  rcases hClause with hClause | hClause
  · exact hAnd.prop clause hClause
  · exact hParity.prop clause hClause

def Matches (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat) : Prop :=
  ∀ variableIndex : Nat, variableIndex < 54 →
    (semanticAssignment W variableIndex ↔
      (CNF.canonicalOnes permutation).contains variableIndex = true)

def literalTrue (v : Sat.Valuation) : Sat.Literal → Prop
  | .pos variableIndex => v variableIndex
  | .neg variableIndex => ¬ v variableIndex

theorem satisfies_of_literalTrue
    (v : Sat.Valuation) (clause : Sat.Clause) (literal : Sat.Literal)
    (hMem : List.Mem literal clause) (hTrue : literalTrue v literal) :
    v.satisfies clause := by
  induction clause with
  | nil => nomatch hMem
  | cons head tail ih =>
      rw [Sat.Valuation.satisfies]
      intro hHead
      cases hMem with
      | head =>
        cases literal <;>
          simp only [literalTrue, Sat.Valuation.neg] at hTrue hHead <;>
          contradiction
      | tail _ hMem => exact ih hMem

theorem exclusionClause_satisfied
    (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat)
    (hNot : ¬ Matches W permutation) :
    (semanticAssignment W).satisfies
      (CNF.structuredExclusionClause permutation) := by
  unfold Matches at hNot
  push_neg at hNot
  obtain ⟨variableIndex, hVariable, hMismatch⟩ := hNot
  let expected := (CNF.canonicalOnes permutation).contains variableIndex
  let literal := if expected then CNF.neg variableIndex else CNF.pos variableIndex
  have hMem : List.Mem literal (CNF.structuredExclusionClause permutation) := by
    unfold CNF.structuredExclusionClause
    apply List.mem_map.mpr
    exact ⟨variableIndex, List.mem_range.mpr hVariable, rfl⟩
  apply satisfies_of_literalTrue (semanticAssignment W)
    (CNF.structuredExclusionClause permutation) literal hMem
  by_cases hExpected : expected = true
  · have hValue : ¬ semanticAssignment W variableIndex := by
      rcases hMismatch with ⟨_, hNotExpected⟩ | ⟨hNotValue, _⟩
      · exact (hNotExpected hExpected).elim
      · exact hNotValue
    dsimp only [literal]
    simp only [hExpected, if_true, literalTrue]
    exact hValue
  · have hExpectedFalse : expected = false :=
      Bool.eq_false_of_not_eq_true hExpected
    have hValue : semanticAssignment W variableIndex := by
      rcases hMismatch with ⟨hValue, _⟩ | ⟨_, hIsExpected⟩
      · exact hValue
      · exact (hExpected hIsExpected).elim
    dsimp only [literal]
    simp only [hExpectedFalse, if_false, literalTrue]
    exact hValue

theorem structuredClassificationFmla_satisfied_of_no_match
    (W : WeightsN 4 3 (ZMod 2)) (hW : EqSystemN 4 3 W)
    (hNoMatch :
      ∀ permutation ∈ CNF.permutations.toList, ¬ Matches W permutation) :
    (semanticAssignment W).satisfies_fmla
      CNF.structuredClassificationFmla := by
  constructor
  intro clause hClause
  rw [CNF.structuredClassificationFmla, List.mem_append] at hClause
  rcases hClause with hClause | hClause
  · rw [List.mem_append] at hClause
    rcases hClause with hClause | hClause
    · obtain ⟨coloring, hColoring, hClause⟩ :=
        List.mem_flatMap.mp hClause
      exact (equationFmla_satisfied W hW
        ⟨coloring, List.mem_range.mp hColoring⟩).prop clause hClause
    · obtain ⟨coloring, hColoring, hClauseEq⟩ :=
        List.mem_map.mp hClause
      cases hClauseEq
      simp only [Sat.Valuation.satisfies, Sat.Valuation.neg, CNF.pos]
      intro hNot
      exact hNot (semanticAssignment_activationVar W
        ⟨coloring, List.mem_range.mp hColoring⟩)
  · obtain ⟨permutation, hPermutation, hClauseEq⟩ :=
      List.mem_map.mp hClause
    cases hClauseEq
    exact exclusionClause_satisfied W permutation
      (hNoMatch permutation hPermutation)

/-- Every four-vertex solution over `ZMod 2` is one of the six coloured
one-factorisations at the level of all 54 support bits. -/
theorem eqSystem_four_support_classification
    (W : WeightsN 4 3 (ZMod 2)) (hW : EqSystemN 4 3 W) :
    ∃ permutation ∈ CNF.permutations.toList, Matches W permutation := by
  by_contra h
  push_neg at h
  have hSat :
      (semanticAssignment W).satisfies_fmla Certificates.classificationCNF := by
    rw [Certificates.classificationCNF_eq,
      ← CNF.structuredClassificationFmla_eq]
    exact structuredClassificationFmla_satisfied_of_no_match W hW h
  exact Certificates.classificationCNF_proof
    (semanticAssignment W) hSat

end QuantumLean.FourVertex


/-! ## Inlined module: QuantumLean.Relabel -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Vertex relabelling

The Formal Conjectures weight type stores a canonical endpoint orientation.
An arbitrary vertex permutation therefore has to pass through
`orderedWeight`, which also swaps the endpoint colors when the order reverses.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Pull weights back along a vertex permutation, normalizing endpoint order. -/
def relabelWeights {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (σ : Equiv.Perm (V N)) :
    WeightsN N D (ZMod 2) :=
  pullbackWeights (orderedWeights W) σ

/-- The symmetric orientation wrapper commutes with vertex relabelling. -/
theorem orderedWeight_relabelWeights
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (σ : Equiv.Perm (V N)) (u v : V N) (i j : Fin D) :
    orderedWeight (relabelWeights W σ) u v i j =
      orderedWeight W (σ u) (σ v) i j := by
  rcases lt_trichotomy u v with huv | huv | huv
  · rw [orderedWeight_of_lt _ _ _ _ _ huv]
    rfl
  · subst v
    simp [orderedWeight]
  · have hNot : ¬u < v := not_lt_of_ge (le_of_lt huv)
    rw [orderedWeight_of_gt _ _ _ _ _ huv]
    change orderedWeight W (σ v) (σ u) j i = _
    exact orderedWeight_swap W (σ v) (σ u) j i

theorem vertices_map_perm {N : Nat} (σ : Equiv.Perm (V N)) :
    ((vertices N).map σ).Perm (vertices N) := by
  apply (List.perm_ext_iff_of_nodup
    ((vertices_nodup N).map σ.injective)
    (vertices_nodup N)).2
  intro vertex
  simp only [List.mem_map, mem_vertices, iff_true]
  exact ⟨σ.symm vertex, by simp⟩

/-- Perfect-matching sums commute with an arbitrary vertex permutation. -/
theorem pmSumN_relabelWeights
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (σ : Equiv.Perm (V N)) (ι : V N → Fin D) :
    pmSumN N D (relabelWeights W σ) ι =
      pmSumN N D W (fun vertex => ι (σ.symm vertex)) := by
  let κ : V N → Fin D := fun vertex => ι (σ.symm vertex)
  have hPull :=
    pmSumList_pullback
      (orderedWeights W) σ σ.injective ι κ
      (fun vertex => by simp [κ]) (vertices N)
  have hPerm :=
    pmSumList_perm (orderedWeights W) κ
      (orderedWeights_sym W κ)
      ((vertices N).map σ) (vertices N)
      ((vertices_nodup N).map σ.injective)
      (vertices_map_perm σ)
  have hCanonical :=
    pmSumList_orderedWeights_eq_of_pairwise_lt
      W κ (vertices N) (vertices_pairwise_lt N)
  unfold pmSumN
  change pmSumList (pullbackWeights (orderedWeights W) σ) ι (vertices N) =
    pmSumList W κ (vertices N)
  exact hPull.trans (hPerm.trans hCanonical)

/-- The monochromatic equation system is invariant under arbitrary vertex
relabeling. -/
theorem relabelWeights_eqSystem
    {N D : Nat} (W : WeightsN N D (ZMod 2))
    (σ : Equiv.Perm (V N)) (hW : EqSystemN N D W) :
    EqSystemN N D (relabelWeights W σ) := by
  intro ι
  let κ : V N → Fin D := fun vertex => ι (σ.symm vertex)
  rw [pmSumN_relabelWeights]
  have hEquation := hW κ
  rw [hEquation]
  have hMono : allEqual κ ↔ allEqual ι := by
    rw [allEqual_iff_forall_eq, allEqual_iff_forall_eq]
    constructor
    · intro h u v
      have huv := h (σ u) (σ v)
      simpa [κ] using huv
    · intro h u v
      exact h (σ.symm u) (σ.symm v)
  by_cases hι : allEqual ι
  · have hκ : allEqual κ := hMono.mpr hι
    simp [hι, hκ]
  · have hκ : ¬allEqual κ := fun h => hι (hMono.mp h)
    simp [hι, hκ]

end QuantumLean


/-! ## Inlined module: QuantumLean.SixVertex -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Six vertices: classified contractions

This module is the bridge from the general characteristic-two contraction to
the exact four-vertex classification.  It deliberately exposes the chosen
pivot and the resulting weights; the existential contraction theorem alone
would hide the data needed by the finite `N = 6` contradiction.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- A recursive perfect matching whose every selected edge has weight one. -/
inductive UnitMatching {N D : Nat}
    (W : WeightsN N D (ZMod 2)) (ι : V N → Fin D) :
    List (V N) → Prop
  | nil : UnitMatching W ι []
  | pair (v : V N) (S : List (V N)) (x : V N)
      (hx : x ∈ S)
      (hEdge : W (mkEdge v x (ι v) (ι x)) = 1)
      (rest : UnitMatching W ι (S.erase x)) :
      UnitMatching W ι (v :: S)

/-- A matching sum equal to one contains a complete recursive matching all of
whose edge factors are one. -/
theorem unitMatching_of_pmSumList_eq_one
    {N D : Nat} (W : WeightsN N D (ZMod 2)) (ι : V N → Fin D) :
    ∀ L : List (V N), pmSumList W ι L = 1 → UnitMatching W ι L := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
      intro hSum
      cases L with
      | nil => exact UnitMatching.nil
      | cons v S =>
          rw [pmSumList_cons] at hSum
          obtain ⟨term, hTerm, hTermOne⟩ :=
            list_exists_eq_one_of_sum_eq_one _ hSum
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
          obtain ⟨hEdge, hRest⟩ :=
            (FourVertex.zmod2_product_eq_one_iff _ _).mp hTermOne
          apply UnitMatching.pair v S x hx hEdge
          have hErase := List.length_erase_add_one hx
          have hRestLength : (S.erase x).length < n := by
            simp only [List.length_cons] at hn
            omega
          exact ih (S.erase x).length hRestLength
            (S.erase x) rfl hRest

/-- A hypothetical six-vertex solution supplies a full matching of three
color-sum-one pivot edges. -/
theorem sixVertex_unitMatching_colorSum
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W) :
    UnitMatching (colorSumWeights W) (fun _ => 0) (vertices 6) := by
  have hTotal := pmSumN_colorSum_eq_one_of_eqSystem W hW (by decide)
  unfold pmSumN at hTotal
  exact unitMatching_of_pmSumList_eq_one
    (colorSumWeights W) (fun _ => 0) (vertices 6) hTotal

theorem zmod2_eq_indicator_of_eq_one_iff
    (x : ZMod 2) (indicator : Bool)
    (h : x = 1 ↔ indicator = true) :
    x = if indicator then 1 else 0 := by
  cases hIndicator : indicator with
  | false =>
      have hne : x ≠ 1 := by
        intro hx
        have := h.mp hx
        simp [hIndicator] at this
      rcases FourVertex.zmod2_eq_zero_or_one x with hx | hx
      · simpa [hIndicator] using hx
      · exact (hne hx).elim
  | true =>
      have hx : x = 1 := h.mpr (by simp [hIndicator])
      simpa [hIndicator] using hx

/-- A classified support bit is exactly its Boolean one-factorisation
indicator, viewed in `ZMod 2`. -/
theorem physicalValue_eq_indicator_of_matches
    (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat)
    (hMatches : FourVertex.Matches W permutation)
    (variableIndex : Nat) (hVariable : variableIndex < 54) :
    FourVertex.physicalValue W variableIndex =
      if (FourVertexCNF.canonicalOnes permutation).contains variableIndex
        then 1 else 0 := by
  have hBit := hMatches variableIndex hVariable
  have hIff :
      FourVertex.physicalValue W variableIndex = 1 ↔
        (FourVertexCNF.canonicalOnes permutation).contains variableIndex = true := by
    simpa [FourVertex.semanticAssignment, hVariable] using hBit
  exact zmod2_eq_indicator_of_eq_one_iff _ _ hIff

/-- `physicalValue` really decodes the 54 support variables into the six
edge blocks and nine color pairs. -/
theorem physicalValue_supportVar
    (W : WeightsN 4 3 (ZMod 2))
    (edge : Fin 6) (left right : Fin 3) :
    FourVertex.physicalValue W
        (FourVertexCNF.supportVar edge left right) =
      let pair := FourVertex.endpoint edge
      W (mkEdge pair.1 pair.2 left right) := by
  fin_cases edge <;> fin_cases left <;> fin_cases right <;>
    rfl

/-- The explicit `ZMod 2` value of one support entry in a classified
four-vertex one-factorisation. -/
def classifiedEntry (permutation : Array Nat)
    (edge : Fin 6) (left right : Fin 3) : ZMod 2 :=
  if (FourVertexCNF.canonicalOnes permutation).contains
      (FourVertexCNF.supportVar edge left right)
    then 1 else 0

/-- Pointwise form of a four-vertex support classification. -/
theorem classifiedEntry_eq_of_matches
    (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat)
    (hMatches : FourVertex.Matches W permutation)
    (edge : Fin 6) (left right : Fin 3) :
    W (mkEdge (FourVertex.endpoint edge).1
        (FourVertex.endpoint edge).2 left right) =
      classifiedEntry permutation edge left right := by
  rw [← physicalValue_supportVar W edge left right]
  exact physicalValue_eq_indicator_of_matches W permutation hMatches
    (FourVertexCNF.supportVar edge left right) (by
      unfold FourVertexCNF.supportVar
      omega)

/-- In every one of the six classified four-vertex patterns, each of the six
edges has exactly one supported color pair. -/
theorem matches_edge_colorSum_one
    (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat)
    (hPermutation : permutation ∈ FourVertexCNF.permutations.toList)
    (hMatches : FourVertex.Matches W permutation)
    (edge : Fin 6) :
    let pair := FourVertex.endpoint edge
    (∑ left : Fin 3, ∑ right : Fin 3,
      W (mkEdge pair.1 pair.2 left right)) = 1 := by
  dsimp only
  calc
    (∑ left : Fin 3, ∑ right : Fin 3,
        W (mkEdge (FourVertex.endpoint edge).1
          (FourVertex.endpoint edge).2 left right)) =
      ∑ left : Fin 3, ∑ right : Fin 3,
        FourVertex.physicalValue W
          (FourVertexCNF.supportVar edge left right) := by
            apply Finset.sum_congr rfl
            intro left _
            apply Finset.sum_congr rfl
            intro right _
            exact (physicalValue_supportVar W edge left right).symm
    _ = ∑ left : Fin 3, ∑ right : Fin 3,
        if (FourVertexCNF.canonicalOnes permutation).contains
            (FourVertexCNF.supportVar edge left right)
          then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro left _
            apply Finset.sum_congr rfl
            intro right _
            apply physicalValue_eq_indicator_of_matches
              W permutation hMatches
            have hEdge : edge.val < 6 := edge.isLt
            have hLeft : left.val < 3 := left.isLt
            have hRight : right.val < 3 := right.isLt
            unfold FourVertexCNF.supportVar
            omega
    _ = 1 := by
      simp only [FourVertexCNF.permutations, List.mem_cons,
        List.not_mem_nil, or_false] at hPermutation
      rcases hPermutation with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals fin_cases edge <;> decide

/-- The three-bit marginal at the first named endpoint of a four-vertex
edge.  `orderedWeight` makes the definition independent of endpoint order. -/
def fourEndpointMarginal
    (W : WeightsN 4 3 (ZMod 2)) (u v : V 4) : Fin 3 → ZMod 2 :=
  fun color => ∑ other : Fin 3, orderedWeight W u v color other

/-- Index of an unordered edge of `K₄` in the order used by the finite
classification.  Diagonal inputs use the harmless default edge zero. -/
def fourEdgeIndex (u v : V 4) : Fin 6 :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

/-- The endpoint marginal read directly from a finite classified support
pattern, with the color coordinates reversed when the endpoints are. -/
def classifiedEndpointMarginal (permutation : Array Nat)
    (u v : V 4) : Fin 3 → ZMod 2 :=
  fun color =>
    if u < v then
      ∑ other : Fin 3,
        classifiedEntry permutation (fourEdgeIndex u v) color other
    else
      ∑ other : Fin 3,
        classifiedEntry permutation (fourEdgeIndex u v) other color

/-- A semantic marginal agrees with the finite marginal decoded from a
matching support classification. -/
theorem fourEndpointMarginal_eq_classifiedEndpointMarginal
    (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat)
    (hMatches : FourVertex.Matches W permutation)
    (u v : V 4) (huv : u ≠ v) :
    fourEndpointMarginal W u v =
      classifiedEndpointMarginal permutation u v := by
  have h01 (left right : Fin 3) :
      W (mkEdge 0 1 left right) =
        classifiedEntry permutation 0 left right := by
    simpa [FourVertex.endpoint, FourVertex.fin4, FourVertex.CNF.endpoints] using
      classifiedEntry_eq_of_matches W permutation hMatches (0 : Fin 6) left right
  have h02 (left right : Fin 3) :
      W (mkEdge 0 2 left right) =
        classifiedEntry permutation 1 left right := by
    simpa [FourVertex.endpoint, FourVertex.fin4, FourVertex.CNF.endpoints] using
      classifiedEntry_eq_of_matches W permutation hMatches (1 : Fin 6) left right
  have h03 (left right : Fin 3) :
      W (mkEdge 0 3 left right) =
        classifiedEntry permutation 2 left right := by
    simpa [FourVertex.endpoint, FourVertex.fin4, FourVertex.CNF.endpoints] using
      classifiedEntry_eq_of_matches W permutation hMatches (2 : Fin 6) left right
  have h12 (left right : Fin 3) :
      W (mkEdge 1 2 left right) =
        classifiedEntry permutation 3 left right := by
    simpa [FourVertex.endpoint, FourVertex.fin4, FourVertex.CNF.endpoints] using
      classifiedEntry_eq_of_matches W permutation hMatches (3 : Fin 6) left right
  have h13 (left right : Fin 3) :
      W (mkEdge 1 3 left right) =
        classifiedEntry permutation 4 left right := by
    simpa [FourVertex.endpoint, FourVertex.fin4, FourVertex.CNF.endpoints] using
      classifiedEntry_eq_of_matches W permutation hMatches (4 : Fin 6) left right
  have h23 (left right : Fin 3) :
      W (mkEdge 2 3 left right) =
        classifiedEntry permutation 5 left right := by
    simpa [FourVertex.endpoint, FourVertex.fin4, FourVertex.CNF.endpoints] using
      classifiedEntry_eq_of_matches W permutation hMatches (5 : Fin 6) left right
  funext color
  fin_cases u <;> fin_cases v <;> fin_cases color <;>
    simp_all [fourEndpointMarginal, classifiedEndpointMarginal,
      fourEdgeIndex, orderedWeight, h01, h02, h03, h12, h13, h23]

/-- Closed finite rigidity check for the six one-factorisation supports. -/
theorem classified_incidentMarginals_ne :
    ∀ permutation ∈ FourVertexCNF.permutations.toList,
      ∀ u v w : V 4, u ≠ v → u ≠ w → v ≠ w →
        classifiedEndpointMarginal permutation u v ≠
          classifiedEndpointMarginal permutation u w := by
  decide

/-- In a classified four-vertex solution, two different edges incident to
the same vertex have different endpoint marginals. -/
theorem matches_incidentMarginals_ne
    (W : WeightsN 4 3 (ZMod 2)) (permutation : Array Nat)
    (hPermutation : permutation ∈ FourVertexCNF.permutations.toList)
    (hMatches : FourVertex.Matches W permutation)
    (u v w : V 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    fourEndpointMarginal W u v ≠ fourEndpointMarginal W u w := by
  rw [fourEndpointMarginal_eq_classifiedEndpointMarginal
      W permutation hMatches u v huv,
    fourEndpointMarginal_eq_classifiedEndpointMarginal
      W permutation hMatches u w huw]
  exact classified_incidentMarginals_ne permutation hPermutation
    u v w huv huw hvw

/-- Semantic form of the incident-marginal rigidity, independent of the
chosen one-factorisation label. -/
theorem eqSystem_four_incidentMarginals_ne
    (W : WeightsN 4 3 (ZMod 2)) (hW : EqSystemN 4 3 W)
    (u v w : V 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    fourEndpointMarginal W u v ≠ fourEndpointMarginal W u w := by
  obtain ⟨permutation, hPermutation, hMatches⟩ :=
    FourVertex.eqSystem_four_support_classification W hW
  exact matches_incidentMarginals_ne W permutation hPermutation hMatches
    u v w huv huw hvw

/-- The color-pair sum of an already ordered ambient edge. -/
def forwardColorSum
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) : ZMod 2 :=
  ∑ left : Fin 3, ∑ right : Fin 3, W (mkEdge u v left right)

/-- Sum a pivot profile over the retained endpoint color. -/
def profileTotal
    (W : WeightsN 6 3 (ZMod 2)) (p u : V 6) : ZMod 2 :=
  ∑ color : Fin 3, pivotProfile W p u color

@[simp]
theorem pivotProfile_relabelWeights
    (W : WeightsN 6 3 (ZMod 2)) (σ : Equiv.Perm (V 6))
    (p u : V 6) (color : Fin 3) :
    pivotProfile (relabelWeights W σ) p u color =
      pivotProfile W (σ p) (σ u) color := by
  simp [pivotProfile, orderedWeight_relabelWeights]

@[simp]
theorem relabelWeights_mkEdge
    (W : WeightsN 6 3 (ZMod 2)) (σ : Equiv.Perm (V 6))
    (u v : V 6) (left right : Fin 3) :
    relabelWeights W σ (mkEdge u v left right) =
      orderedWeight W (σ u) (σ v) left right := by
  rfl

@[simp]
theorem relabelWeights_apply_edge
    (W : WeightsN 6 3 (ZMod 2)) (σ : Equiv.Perm (V 6))
    (edge : EdgeN 6 3) :
    relabelWeights W σ edge =
      orderedWeight W (σ edge.u) (σ edge.v) edge.i edge.j := by
  rfl

/-- Symmetric color-pair sum, with endpoint order normalized by
`orderedWeight`. -/
def edgeColorSum
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) : ZMod 2 :=
  ∑ left : Fin 3, ∑ right : Fin 3,
    orderedWeight W u v left right

/-- A recursive matching of color-sum-one edges, expressed with the symmetric
`edgeColorSum` used by arbitrary pivot contraction. -/
inductive EdgeSumUnitMatching
    (W : WeightsN 6 3 (ZMod 2)) : List (V 6) → Prop
  | nil : EdgeSumUnitMatching W []
  | pair (v : V 6) (S : List (V 6)) (x : V 6)
      (hx : x ∈ S) (hEdge : edgeColorSum W v x = 1)
      (rest : EdgeSumUnitMatching W (S.erase x)) :
      EdgeSumUnitMatching W (v :: S)

theorem profileTotal_eq_edgeColorSum
    (W : WeightsN 6 3 (ZMod 2)) (p u : V 6) :
    profileTotal W p u = edgeColorSum W p u := by
  unfold profileTotal pivotProfile edgeColorSum
  rw [Finset.sum_comm]

theorem unitMatching_colorSum_to_edgeSum
    (W : WeightsN 6 3 (ZMod 2)) :
    ∀ L : List (V 6), L.Pairwise (· < ·) →
      UnitMatching (colorSumWeights W) (fun _ => 0) L →
      EdgeSumUnitMatching W L := by
  intro L hPair hMatching
  induction hMatching with
  | nil => exact EdgeSumUnitMatching.nil
  | pair v S x hx hEdge rest ih =>
      have hvx : v < x := (List.pairwise_cons.mp hPair).1 x hx
      apply EdgeSumUnitMatching.pair v S x hx
      · simpa [colorSumWeights, mkEdge, edgeColorSum,
          orderedWeight_of_lt, hvx] using hEdge
      · exact ih ((List.pairwise_cons.mp hPair).2.erase x)

theorem sixVertex_edgeSum_unitMatching
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W) :
    EdgeSumUnitMatching W (vertices 6) := by
  exact unitMatching_colorSum_to_edgeSum W (vertices 6)
    (vertices_pairwise_lt 6) (sixVertex_unitMatching_colorSum W hW)

theorem endpoint_lt (edge : Fin 6) :
    (FourVertex.endpoint edge).1 < (FourVertex.endpoint edge).2 := by
  fin_cases edge <;> decide

theorem forwardColorSum_eq_edgeColorSum_of_lt
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) (huv : u < v) :
    forwardColorSum W u v = edgeColorSum W u v := by
  simp [forwardColorSum, edgeColorSum, orderedWeight_of_lt, huv]

theorem edgeColorSum_relabelWeights
    (W : WeightsN 6 3 (ZMod 2)) (σ : Equiv.Perm (V 6))
    (u v : V 6) :
    edgeColorSum (relabelWeights W σ) u v =
      edgeColorSum W (σ u) (σ v) := by
  simp [edgeColorSum, orderedWeight_relabelWeights]

/-- The transposition that moves `p` to the canonical first vertex. -/
def moveToZero (p : V 6) : Equiv.Perm (V 6) :=
  Equiv.swap 0 p

/-- The new label of an old vertex after moving `p` to zero. -/
def pivotPreimage (p q : V 6) : V 6 :=
  (moveToZero p).symm q

@[simp]
theorem moveToZero_zero (p : V 6) : moveToZero p 0 = p := by
  simp [moveToZero]

@[simp]
theorem moveToZero_pivotPreimage (p q : V 6) :
    moveToZero p (pivotPreimage p q) = q := by
  simp [pivotPreimage]

theorem pivotPreimage_ne_zero {p q : V 6} (hpq : p ≠ q) :
    pivotPreimage p q ≠ 0 := by
  intro hZero
  have hImage := congrArg (moveToZero p) hZero
  have hqp : q = p := by
    simpa using hImage
  exact hpq hqp.symm

/-- Contracting any specified color-sum-one edge from vertex zero in a
six-vertex solution produces one of the six classified four-vertex support
patterns. -/
theorem sixVertex_contraction_support_classification
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (q : V 6) (hq : q ≠ 0)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1) :
    ∃ permutation ∈ FourVertexCNF.permutations.toList,
      FourVertex.Matches (reducedWeights W q hq) permutation := by
  have hReduced : EqSystemN 4 3 (reducedWeights W q hq) :=
    eqSystem_contract_at_zero_zmod2 (n := 4) (by decide) W hW q hq hPivot
  exact FourVertex.eqSystem_four_support_classification
    (reducedWeights W q hq) hReduced

/-- The four-vertex contraction at an arbitrary ordered pivot edge, after
moving its first endpoint to zero. -/
def arbitraryReducedWeights
    (W : WeightsN 6 3 (ZMod 2)) (p q : V 6) (hpq : p ≠ q) :
    WeightsN 4 3 (ZMod 2) :=
  reducedWeights (relabelWeights W (moveToZero p))
    (pivotPreimage p q) (pivotPreimage_ne_zero hpq)

/-- Any color-sum-one pivot has an exactly classified arbitrary contraction,
not merely the aggregate Plücker consequence. -/
theorem sixVertex_arbitrary_contraction_support_classification
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (p q : V 6) (hpq : p ≠ q)
    (hPivot : edgeColorSum W p q = 1) :
    ∃ permutation ∈ FourVertexCNF.permutations.toList,
      FourVertex.Matches (arbitraryReducedWeights W p q hpq) permutation := by
  let σ := moveToZero p
  let q' := pivotPreimage p q
  have hq' : q' ≠ 0 := pivotPreimage_ne_zero hpq
  have hRelabelled : EqSystemN 6 3 (relabelWeights W σ) :=
    relabelWeights_eqSystem W σ hW
  have hZeroLt : (0 : V 6) < q' := Fin.pos_iff_ne_zero.mpr hq'
  have hPivot' :
      (∑ a : Fin 3, ∑ b : Fin 3,
        relabelWeights W σ (mkEdge 0 q' a b)) = 1 := by
    calc
      (∑ a : Fin 3, ∑ b : Fin 3,
          relabelWeights W σ (mkEdge 0 q' a b)) =
          forwardColorSum (relabelWeights W σ) 0 q' := rfl
      _ = edgeColorSum (relabelWeights W σ) 0 q' :=
        forwardColorSum_eq_edgeColorSum_of_lt _ _ _ hZeroLt
      _ = edgeColorSum W (σ 0) (σ q') :=
        edgeColorSum_relabelWeights W σ 0 q'
      _ = edgeColorSum W p q := by
        simp [σ, q']
      _ = 1 := hPivot
  simpa [arbitraryReducedWeights, σ, q', hq'] using
    sixVertex_contraction_support_classification
      (relabelWeights W σ) hRelabelled q' hq' hPivot'

set_option maxHeartbeats 1000000 in
/-- Pointwise rank-two equation exposed by an arbitrary classified
contraction.  Endpoint colors follow the residual enumeration, while the
ambient edge is evaluated through the symmetric `orderedWeight` wrapper. -/
theorem arbitrary_contraction_entry_eq_classifiedEntry
    (W : WeightsN 6 3 (ZMod 2))
    (p q : V 6) (hpq : p ≠ q)
    (permutation : Array Nat)
    (hMatches :
      FourVertex.Matches (arbitraryReducedWeights W p q hpq) permutation)
    (edge : Fin 6) (left right : Fin 3) :
    let σ := moveToZero p
    let q' := pivotPreimage p q
    let pair := FourVertex.endpoint edge
    let u' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.1
    let v' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.2
    orderedWeight W (σ u') (σ v') left right +
        (pivotProfile W p (σ u') left *
            pivotProfile W q (σ v') right +
          pivotProfile W p (σ v') right *
            pivotProfile W q (σ u') left) =
      classifiedEntry permutation edge left right := by
  let σ := moveToZero p
  let q' := pivotPreimage p q
  have hEntry := classifiedEntry_eq_of_matches
    (arbitraryReducedWeights W p q hpq) permutation hMatches edge left right
  change
    contractedWeights (relabelWeights W σ) q'
        (mkEdge
          (residualVertex q' (pivotPreimage_ne_zero hpq)
            (FourVertex.endpoint edge).1)
          (residualVertex q' (pivotPreimage_ne_zero hpq)
            (FourVertex.endpoint edge).2)
          left right) =
      classifiedEntry permutation edge left right at hEntry
  rw [contractedWeights_apply] at hEntry
  simp only [pivotProfile_relabelWeights] at hEntry
  dsimp only
  simpa [relabelWeights, pullbackWeights,
    orderedWeights, mkEdge, σ, q'] using hEntry

/-- The three-bit marginal at a named endpoint of a six-vertex edge. -/
def sixEndpointMarginal
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) : Fin 3 → ZMod 2 :=
  fun color => pivotProfile W v u color

theorem sixEndpointMarginal_apply
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) (color : Fin 3) :
    sixEndpointMarginal W u v color =
      ∑ other : Fin 3, orderedWeight W u v color other := by
  unfold sixEndpointMarginal pivotProfile
  apply Finset.sum_congr rfl
  intro other _
  exact orderedWeight_swap W v u other color

set_option maxHeartbeats 2000000 in
/-- Taking the marginal of an arbitrary rank-two contraction adds the same
pivot-dependent shift to every residual edge incident to a fixed vertex. -/
theorem fourEndpointMarginal_arbitraryReducedWeights
    (W : WeightsN 6 3 (ZMod 2))
    (p q : V 6) (hpq : p ≠ q)
    (x y : V 4) (hxy : x ≠ y)
    (hpY :
      let σ := moveToZero p
      let q' := pivotPreimage p q
      let y' := residualVertex q' (pivotPreimage_ne_zero hpq) y
      edgeColorSum W p (σ y') = 1)
    (hqY :
      let σ := moveToZero p
      let q' := pivotPreimage p q
      let y' := residualVertex q' (pivotPreimage_ne_zero hpq) y
      edgeColorSum W q (σ y') = 1) :
    let σ := moveToZero p
    let q' := pivotPreimage p q
    let x' := residualVertex q' (pivotPreimage_ne_zero hpq) x
    let y' := residualVertex q' (pivotPreimage_ne_zero hpq) y
    fourEndpointMarginal (arbitraryReducedWeights W p q hpq) x y =
      fun color =>
        sixEndpointMarginal W (σ x') (σ y') color +
          sixEndpointMarginal W (σ x') p color +
          sixEndpointMarginal W (σ x') q color := by
  let σ := moveToZero p
  let q' := pivotPreimage p q
  let x' := residualVertex q' (pivotPreimage_ne_zero hpq) x
  let y' := residualVertex q' (pivotPreimage_ne_zero hpq) y
  have hpTotal : profileTotal W p (σ y') = 1 := by
    rw [profileTotal_eq_edgeColorSum]
    exact hpY
  have hqTotal : profileTotal W q (σ y') = 1 := by
    rw [profileTotal_eq_edgeColorSum]
    exact hqY
  funext color
  rcases lt_trichotomy x y with hlt | heq | hgt
  · rw [fourEndpointMarginal]
    simp only [orderedWeight_of_lt _ _ _ _ _ hlt]
    change
      (∑ other : Fin 3,
        contractedWeights (relabelWeights W σ) q'
          (mkEdge x' y' color other)) = _
    simp_rw [contractedWeights_apply]
    simp only [Finset.sum_add_distrib]
    simp only [relabelWeights_apply_edge, pivotProfile_relabelWeights, mkEdge,
      moveToZero_zero, moveToZero_pivotPreimage, σ, q']
    rw [← sixEndpointMarginal_apply]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    change
      sixEndpointMarginal W (σ x') (σ y') color +
          (pivotProfile W p (σ x') color * profileTotal W q (σ y') +
            profileTotal W p (σ y') * pivotProfile W q (σ x') color) = _
    rw [hpTotal, hqTotal]
    simp [sixEndpointMarginal, add_assoc, σ, q', x', y']
  · exact (hxy heq).elim
  · rw [fourEndpointMarginal]
    simp only [orderedWeight_of_gt _ _ _ _ _ hgt]
    change
      (∑ other : Fin 3,
        contractedWeights (relabelWeights W σ) q'
          (mkEdge y' x' other color)) = _
    simp_rw [contractedWeights_apply]
    simp only [Finset.sum_add_distrib]
    simp only [relabelWeights_apply_edge, pivotProfile_relabelWeights, mkEdge,
      moveToZero_zero, moveToZero_pivotPreimage, σ, q']
    have hSwap :
        (∑ other : Fin 3,
          orderedWeight W (σ y') (σ x') other color) =
        sixEndpointMarginal W (σ x') (σ y') color := by
      rw [sixEndpointMarginal_apply]
      apply Finset.sum_congr rfl
      intro other _
      exact orderedWeight_swap W (σ y') (σ x') other color
    rw [hSwap]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change
      sixEndpointMarginal W (σ x') (σ y') color +
          (profileTotal W p (σ y') * pivotProfile W q (σ x') color +
            pivotProfile W p (σ x') color * profileTotal W q (σ y')) = _
    rw [hpTotal, hqTotal]
    simp [sixEndpointMarginal, add_comm, add_left_comm, add_assoc,
      σ, q', x', y']

/-- Every edge of a valid four-vertex contraction has color-pair sum one.
This is the aggregate consequence of the exact support classification used by
the finite six-vertex obstruction. -/
theorem sixVertex_contraction_edge_colorSum_one
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (q : V 6) (hq : q ≠ 0)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1)
    (edge : Fin 6) :
    let pair := FourVertex.endpoint edge
    (∑ left : Fin 3, ∑ right : Fin 3,
      reducedWeights W q hq
        (mkEdge pair.1 pair.2 left right)) = 1 := by
  obtain ⟨permutation, hPermutation, hMatches⟩ :=
    sixVertex_contraction_support_classification W hW q hq hPivot
  exact matches_edge_colorSum_one
    (reducedWeights W q hq) permutation hPermutation hMatches edge

/- Expanded aggregate form of a classified contraction edge.  The residual
enumeration is ordered, so `forwardColorSum` uses the same endpoint orientation
as the pulled-back Formal Conjectures weight. -/
set_option maxHeartbeats 1000000 in
theorem sixVertex_contraction_aggregate_relation
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (q : V 6) (hq : q ≠ 0)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1)
    (edge : Fin 6) :
    let pair := FourVertex.endpoint edge
    let u := residualVertex q hq pair.1
    let v := residualVertex q hq pair.2
    forwardColorSum W u v +
        profileTotal W 0 u * profileTotal W q v +
        profileTotal W 0 v * profileTotal W q u = 1 := by
  let pair := FourVertex.endpoint edge
  let u := residualVertex q hq pair.1
  let v := residualVertex q hq pair.2
  have hContracted :=
    sixVertex_contraction_edge_colorSum_one W hW q hq hPivot edge
  change (∑ left : Fin 3, ∑ right : Fin 3,
    contractedWeights W q (mkEdge u v left right)) = 1 at hContracted
  change forwardColorSum W u v +
      profileTotal W 0 u * profileTotal W q v +
      profileTotal W 0 v * profileTotal W q u = 1
  simp only [contractedWeights_apply, mkEdge] at hContracted
  simp_rw [Finset.sum_add_distrib] at hContracted
  have hFirst :
      (∑ left : Fin 3, ∑ right : Fin 3,
        pivotProfile W 0 u left * pivotProfile W q v right) =
        profileTotal W 0 u * profileTotal W q v := by
    exact (Fintype.sum_mul_sum
      (fun left : Fin 3 => pivotProfile W 0 u left)
      (fun right : Fin 3 => pivotProfile W q v right)).symm
  have hSecond :
      (∑ left : Fin 3, ∑ right : Fin 3,
        pivotProfile W 0 v right * pivotProfile W q u left) =
        profileTotal W 0 v * profileTotal W q u := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_mul_sum
      (fun right : Fin 3 => pivotProfile W 0 v right)
      (fun left : Fin 3 => pivotProfile W q u left)).symm
  rw [hFirst, hSecond] at hContracted
  simpa [forwardColorSum, mkEdge, add_assoc] using hContracted

/-- Symmetric Plücker-style relation forced by a classified contraction. -/
theorem sixVertex_contraction_edgeSum_relation
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (q : V 6) (hq : q ≠ 0)
    (hPivot :
      (∑ a : Fin 3, ∑ b : Fin 3, W (mkEdge 0 q a b)) = 1)
    (edge : Fin 6) :
    let pair := FourVertex.endpoint edge
    let u := residualVertex q hq pair.1
    let v := residualVertex q hq pair.2
    edgeColorSum W u v +
        edgeColorSum W 0 u * edgeColorSum W q v +
        edgeColorSum W 0 v * edgeColorSum W q u = 1 := by
  let pair := FourVertex.endpoint edge
  let u := residualVertex q hq pair.1
  let v := residualVertex q hq pair.2
  have hRelation :=
    sixVertex_contraction_aggregate_relation W hW q hq hPivot edge
  change forwardColorSum W u v +
      profileTotal W 0 u * profileTotal W q v +
      profileTotal W 0 v * profileTotal W q u = 1 at hRelation
  change edgeColorSum W u v +
      edgeColorSum W 0 u * edgeColorSum W q v +
      edgeColorSum W 0 v * edgeColorSum W q u = 1
  have huv : u < v :=
    residualVertex_strictMono q hq (endpoint_lt edge)
  simpa [profileTotal_eq_edgeColorSum,
    forwardColorSum_eq_edgeColorSum_of_lt W u v huv] using hRelation

/-- The classified-contraction relation for an arbitrary color-sum-one pivot
edge, obtained by a kernel-checked vertex transposition. -/
theorem sixVertex_arbitrary_pivot_edgeSum_relation
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (p q : V 6) (hpq : p ≠ q)
    (hPivot : edgeColorSum W p q = 1)
    (edge : Fin 6) :
    let σ := moveToZero p
    let q' := pivotPreimage p q
    let pair := FourVertex.endpoint edge
    let u' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.1
    let v' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.2
    edgeColorSum W (σ u') (σ v') +
        edgeColorSum W p (σ u') * edgeColorSum W q (σ v') +
        edgeColorSum W p (σ v') * edgeColorSum W q (σ u') = 1 := by
  let σ := moveToZero p
  let q' := pivotPreimage p q
  have hq' : q' ≠ 0 := pivotPreimage_ne_zero hpq
  have hRelabelled : EqSystemN 6 3 (relabelWeights W σ) :=
    relabelWeights_eqSystem W σ hW
  have hZeroLt : (0 : V 6) < q' := Fin.pos_iff_ne_zero.mpr hq'
  have hPivot' :
      (∑ a : Fin 3, ∑ b : Fin 3,
        relabelWeights W σ (mkEdge 0 q' a b)) = 1 := by
    calc
      (∑ a : Fin 3, ∑ b : Fin 3,
          relabelWeights W σ (mkEdge 0 q' a b)) =
          forwardColorSum (relabelWeights W σ) 0 q' := rfl
      _ = edgeColorSum (relabelWeights W σ) 0 q' :=
        forwardColorSum_eq_edgeColorSum_of_lt _ _ _ hZeroLt
      _ = edgeColorSum W (σ 0) (σ q') :=
        edgeColorSum_relabelWeights W σ 0 q'
      _ = edgeColorSum W p q := by
        simp [σ, q']
      _ = 1 := hPivot
  have hRelation :=
    sixVertex_contraction_edgeSum_relation
      (relabelWeights W σ) hRelabelled q' hq' hPivot' edge
  dsimp only at hRelation ⊢
  simpa [edgeColorSum_relabelWeights, σ, q'] using hRelation

/-- Every hypothetical six-vertex solution has at least one explicitly
classified contraction incident to vertex zero. -/
theorem exists_sixVertex_contraction_support_classification
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W) :
    ∃ q : V 6, ∃ hq : q ≠ 0,
      ∃ permutation ∈ FourVertexCNF.permutations.toList,
        FourVertex.Matches (reducedWeights W q hq) permutation := by
  obtain ⟨q, hq, hPivot⟩ := exists_colorSum_pivot_zero W hW
  obtain ⟨permutation, hPermutation, hMatches⟩ :=
    sixVertex_contraction_support_classification W hW q hq hPivot
  exact ⟨q, hq, permutation, hPermutation, hMatches⟩

end QuantumLean


/-! ## Inlined module: QuantumLean.SixVertexBase -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Six vertices: the aggregate obstruction

This module isolates the fifteen aggregate edge sums of a hypothetical
six-vertex solution.  The mass-completion implication is proved algebraically
from the three unit matching edges and the pivot relations; no enumeration of
the `2^15` assignments is needed.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- An unordered edge of the complete graph on six vertices, stored in
increasing endpoint order. -/
abbrev SixEdge := { edge : V 6 × V 6 // edge.1 < edge.2 }

/-- The canonical unordered edge determined by two distinct vertices. -/
def sixEdgeOf (u v : V 6) (huv : u ≠ v) : SixEdge :=
  if h : u < v then
    ⟨(u, v), h⟩
  else
    ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) huv.symm⟩

/-- Read a fifteen-bit edge assignment on an ordered pair.  The diagonal is
set to zero only to make this a total function. -/
def finiteEdgeValue (assignment : SixEdge → ZMod 2)
    (u v : V 6) : ZMod 2 :=
  if huv : u = v then 0 else assignment (sixEdgeOf u v huv)

private def e01 : SixEdge := ⟨(0, 1), by decide⟩
private def e02 : SixEdge := ⟨(0, 2), by decide⟩
private def e03 : SixEdge := ⟨(0, 3), by decide⟩
private def e04 : SixEdge := ⟨(0, 4), by decide⟩
private def e05 : SixEdge := ⟨(0, 5), by decide⟩
private def e12 : SixEdge := ⟨(1, 2), by decide⟩
private def e13 : SixEdge := ⟨(1, 3), by decide⟩
private def e14 : SixEdge := ⟨(1, 4), by decide⟩
private def e15 : SixEdge := ⟨(1, 5), by decide⟩
private def e23 : SixEdge := ⟨(2, 3), by decide⟩
private def e24 : SixEdge := ⟨(2, 4), by decide⟩
private def e25 : SixEdge := ⟨(2, 5), by decide⟩
private def e34 : SixEdge := ⟨(3, 4), by decide⟩
private def e35 : SixEdge := ⟨(3, 5), by decide⟩
private def e45 : SixEdge := ⟨(4, 5), by decide⟩

/-- The fifteen perfect matchings of `K₆`. -/
def sixPerfectMatchings : List (SixEdge × SixEdge × SixEdge) :=
  [ (e01, e23, e45), (e01, e24, e35), (e01, e25, e34)
  , (e02, e13, e45), (e02, e14, e35), (e02, e15, e34)
  , (e03, e12, e45), (e03, e14, e25), (e03, e15, e24)
  , (e04, e12, e35), (e04, e13, e25), (e04, e15, e23)
  , (e05, e12, e34), (e05, e13, e24), (e05, e14, e23) ]

/-- Some perfect matching consists entirely of unit edges. -/
def HasUnitPerfectMatching (assignment : SixEdge → ZMod 2) : Prop :=
  ∃ matching ∈ sixPerfectMatchings,
    assignment matching.1 = 1 ∧
    assignment matching.2.1 = 1 ∧
    assignment matching.2.2 = 1

instance (assignment : SixEdge → ZMod 2) :
    Decidable (HasUnitPerfectMatching assignment) := by
  unfold HasUnitPerfectMatching
  infer_instance

/-- Two stored unordered edges have no common endpoint. -/
def DisjointSixEdges (first second : SixEdge) : Prop :=
  first.1.1 ≠ second.1.1 ∧ first.1.1 ≠ second.1.2 ∧
  first.1.2 ≠ second.1.1 ∧ first.1.2 ≠ second.1.2

/-- Every unit edge can be used as a pivot, and every disjoint residual edge
satisfies the aggregate contraction relation. -/
def HasAllPivotRelations (assignment : SixEdge → ZMod 2) : Prop :=
  ∀ pivot residual : SixEdge,
    DisjointSixEdges pivot residual → assignment pivot = 1 →
      assignment residual +
          finiteEdgeValue assignment pivot.1.1 residual.1.1 *
            finiteEdgeValue assignment pivot.1.2 residual.1.2 +
          finiteEdgeValue assignment pivot.1.1 residual.1.2 *
            finiteEdgeValue assignment pivot.1.2 residual.1.1 = 1

instance (assignment : SixEdge → ZMod 2) :
    Decidable (HasAllPivotRelations assignment) := by
  unfold HasAllPivotRelations DisjointSixEdges
  infer_instance

/-- Addition is its own subtraction in the two-element field. -/
private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = (2 : ZMod 2) * x := (two_mul x).symm
    _ = 0 * x := by rw [show (2 : ZMod 2) = 0 by decide]
    _ = 0 := zero_mul x

private theorem zmod2_neg_self (x : ZMod 2) : -x = x := by
  exact (eq_neg_of_add_eq_zero_left (zmod2_add_self x)).symm

/-- A stack-friendly concrete representation of the fifteen edge bits. -/
structure FiniteSixAssignment where
  a01 : ZMod 2
  a02 : ZMod 2
  a03 : ZMod 2
  a04 : ZMod 2
  a05 : ZMod 2
  a12 : ZMod 2
  a13 : ZMod 2
  a14 : ZMod 2
  a15 : ZMod 2
  a23 : ZMod 2
  a24 : ZMod 2
  a25 : ZMod 2
  a34 : ZMod 2
  a35 : ZMod 2
  a45 : ZMod 2
  deriving DecidableEq

/-- Decode the concrete record as an assignment on stored unordered edges. -/
def FiniteSixAssignment.value
    (assignment : FiniteSixAssignment) (edge : SixEdge) : ZMod 2 :=
  if edge = e01 then assignment.a01 else
  if edge = e02 then assignment.a02 else
  if edge = e03 then assignment.a03 else
  if edge = e04 then assignment.a04 else
  if edge = e05 then assignment.a05 else
  if edge = e12 then assignment.a12 else
  if edge = e13 then assignment.a13 else
  if edge = e14 then assignment.a14 else
  if edge = e15 then assignment.a15 else
  if edge = e23 then assignment.a23 else
  if edge = e24 then assignment.a24 else
  if edge = e25 then assignment.a25 else
  if edge = e34 then assignment.a34 else
  if edge = e35 then assignment.a35 else
  assignment.a45

/-- Binary pivot completion after the unit matching is moved to the canonical
edges `01`, `23`, and `45`.

Writing `t_x = (s_0x, s_1x)`, the pivot-`01` relations express every residual
edge as `1 + det(t_x,t_y)`.  The unit edges `23` and `45` make the corresponding
determinants zero.  The pivot-`23` relations then give
`t_4 = t_5 = (1,1) + t_2 + t_3`; the pivot-`45` relations give
`t_2 = t_3 = (1,1) + t_4 + t_5`.  Hence all four vectors are `(1,1)`, and the
remaining pivot-`01` relations make every residual edge one. -/
theorem all_edges_one_of_canonical_matching_and_relations :
    ∀ a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : ZMod 2,
    let assignment : FiniteSixAssignment :=
      ⟨a01, a02, a03, a04, a05, a12, a13, a14, a15,
        a23, a24, a25, a34, a35, a45⟩;
      assignment.value e01 = 1 →
      assignment.value e23 = 1 →
      assignment.value e45 = 1 →
      HasAllPivotRelations assignment.value →
      ∀ edge : SixEdge, assignment.value edge = 1 := by
  intro a01 a02 a03 a04 a05 a12 a13 a14 a15
    a23 a24 a25 a34 a35 a45
  dsimp only
  intro h01 h23 h45 hRelations
  have h0123 := hRelations e01 e23
    (by change (0 : V 6) ≠ 2 ∧ 0 ≠ 3 ∧ 1 ≠ 2 ∧ 1 ≠ 3; decide) h01
  have h0124 := hRelations e01 e24
    (by change (0 : V 6) ≠ 2 ∧ 0 ≠ 4 ∧ 1 ≠ 2 ∧ 1 ≠ 4; decide) h01
  have h0125 := hRelations e01 e25
    (by change (0 : V 6) ≠ 2 ∧ 0 ≠ 5 ∧ 1 ≠ 2 ∧ 1 ≠ 5; decide) h01
  have h0134 := hRelations e01 e34
    (by change (0 : V 6) ≠ 3 ∧ 0 ≠ 4 ∧ 1 ≠ 3 ∧ 1 ≠ 4; decide) h01
  have h0135 := hRelations e01 e35
    (by change (0 : V 6) ≠ 3 ∧ 0 ≠ 5 ∧ 1 ≠ 3 ∧ 1 ≠ 5; decide) h01
  have h0145 := hRelations e01 e45
    (by change (0 : V 6) ≠ 4 ∧ 0 ≠ 5 ∧ 1 ≠ 4 ∧ 1 ≠ 5; decide) h01
  have h2304 := hRelations e23 e04
    (by change (2 : V 6) ≠ 0 ∧ 2 ≠ 4 ∧ 3 ≠ 0 ∧ 3 ≠ 4; decide) h23
  have h2305 := hRelations e23 e05
    (by change (2 : V 6) ≠ 0 ∧ 2 ≠ 5 ∧ 3 ≠ 0 ∧ 3 ≠ 5; decide) h23
  have h2314 := hRelations e23 e14
    (by change (2 : V 6) ≠ 1 ∧ 2 ≠ 4 ∧ 3 ≠ 1 ∧ 3 ≠ 4; decide) h23
  have h2315 := hRelations e23 e15
    (by change (2 : V 6) ≠ 1 ∧ 2 ≠ 5 ∧ 3 ≠ 1 ∧ 3 ≠ 5; decide) h23
  have h4502 := hRelations e45 e02
    (by change (4 : V 6) ≠ 0 ∧ 4 ≠ 2 ∧ 5 ≠ 0 ∧ 5 ≠ 2; decide) h45
  have h4503 := hRelations e45 e03
    (by change (4 : V 6) ≠ 0 ∧ 4 ≠ 3 ∧ 5 ≠ 0 ∧ 5 ≠ 3; decide) h45
  have h4512 := hRelations e45 e12
    (by change (4 : V 6) ≠ 1 ∧ 4 ≠ 2 ∧ 5 ≠ 1 ∧ 5 ≠ 2; decide) h45
  have h4513 := hRelations e45 e13
    (by change (4 : V 6) ≠ 1 ∧ 4 ≠ 3 ∧ 5 ≠ 1 ∧ 5 ≠ 3; decide) h45
  simp [finiteEdgeValue, FiniteSixAssignment.value, sixEdgeOf,
    e01, e02, e03, e04, e05, e12, e13, e14, e15,
    e23, e24, e25, e34, e35, e45] at h01 h23 h45
  simp [finiteEdgeValue, FiniteSixAssignment.value, sixEdgeOf,
    e01, e02, e03, e04, e05, e12, e13, e14, e15,
    e23, e24, e25, e34, e35, e45] at h0123 h0124 h0125 h0134 h0135 h0145
  simp [finiteEdgeValue, FiniteSixAssignment.value, sixEdgeOf,
    e01, e02, e03, e04, e05, e12, e13, e14, e15,
    e23, e24, e25, e34, e35, e45] at h2304 h2305 h2314 h2315
  simp [finiteEdgeValue, FiniteSixAssignment.value, sixEdgeOf,
    e01, e02, e03, e04, e05, e12, e13, e14, e15,
    e23, e24, e25, e34, e35, e45] at h4502 h4503 h4512 h4513
  have hTwo : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
  have hDet23 : a02 * a13 + a03 * a12 = 0 := by
    linear_combination h0123 + h23 - (a23 - 1) * hTwo
  have hDet45 : a04 * a15 + a05 * a14 = 0 := by
    linear_combination h0145 + h45 - (a45 - 1) * hTwo
  have ht04 : a04 = 1 + a02 + a03 := by
    linear_combination
      h2304 + a02 * h0134 + a03 * h0124 + a04 * hDet23 -
      (a04*a02*a13 + a04*a03*a12 + a02*a03*a14 +
        a02*a34 + a03*a24) * hTwo
  have ht14 : a14 = 1 + a12 + a13 := by
    linear_combination
      h2314 + a12 * h0134 + a13 * h0124 + a14 * hDet23 -
      (a14*a12*a03 + a14*a13*a02 + a12*a13*a04 +
        a12*a34 + a13*a24) * hTwo
  have ht05 : a05 = 1 + a02 + a03 := by
    linear_combination
      h2305 + a02 * h0135 + a03 * h0125 + a05 * hDet23 -
      (a05*a02*a13 + a05*a03*a12 + a02*a03*a15 +
        a02*a35 + a03*a25) * hTwo
  have ht15 : a15 = 1 + a12 + a13 := by
    linear_combination
      h2315 + a12 * h0135 + a13 * h0125 + a15 * hDet23 -
      (a15*a12*a03 + a15*a13*a02 + a12*a13*a05 +
        a12*a35 + a13*a25) * hTwo
  have ht02 : a02 = 1 + a04 + a05 := by
    linear_combination
      h4502 + a04 * h0125 + a05 * h0124 + a02 * hDet45 -
      (a02*a04*a15 + a02*a05*a14 + a04*a05*a12 +
        a04*a25 + a05*a24) * hTwo
  have ht12 : a12 = 1 + a14 + a15 := by
    linear_combination
      h4512 + a14 * h0125 + a15 * h0124 + a12 * hDet45 -
      (a12*a14*a05 + a12*a15*a04 + a14*a15*a02 +
        a14*a25 + a15*a24) * hTwo
  have ht03 : a03 = 1 + a04 + a05 := by
    linear_combination
      h4503 + a04 * h0135 + a05 * h0134 + a03 * hDet45 -
      (a03*a04*a15 + a03*a05*a14 + a04*a05*a13 +
        a04*a35 + a05*a34) * hTwo
  have ht13 : a13 = 1 + a14 + a15 := by
    linear_combination
      h4513 + a14 * h0135 + a15 * h0134 + a13 * hDet45 -
      (a13*a14*a05 + a13*a15*a04 + a14*a15*a03 +
        a14*a35 + a15*a34) * hTwo
  have h0405 : a04 = a05 := ht04.trans ht05.symm
  have h1415 : a14 = a15 := ht14.trans ht15.symm
  have h02 : a02 = 1 := by
    calc
      a02 = 1 + a04 + a05 := ht02
      _ = 1 := by rw [← h0405, add_assoc, zmod2_add_self, add_zero]
  have h12 : a12 = 1 := by
    calc
      a12 = 1 + a14 + a15 := ht12
      _ = 1 := by rw [← h1415, add_assoc, zmod2_add_self, add_zero]
  have h03 : a03 = 1 := by
    calc
      a03 = 1 + a04 + a05 := ht03
      _ = 1 := by rw [← h0405, add_assoc, zmod2_add_self, add_zero]
  have h13 : a13 = 1 := by
    calc
      a13 = 1 + a14 + a15 := ht13
      _ = 1 := by rw [← h1415, add_assoc, zmod2_add_self, add_zero]
  have h04 : a04 = 1 := by
    rw [h02, h03] at ht04
    norm_num at ht04 ⊢
    exact ht04
  have h05 : a05 = 1 := h0405 ▸ h04
  have h14 : a14 = 1 := by
    rw [h12, h13] at ht14
    norm_num at ht14 ⊢
    exact ht14
  have h15 : a15 = 1 := h1415 ▸ h14
  have h24 : a24 = 1 := by
    rw [h02, h12, h04, h14] at h0124
    norm_num at h0124 ⊢
    exact (eq_neg_of_add_eq_zero_left h0124).trans (zmod2_neg_self 1)
  have h25 : a25 = 1 := by
    rw [h02, h12, h05, h15] at h0125
    norm_num at h0125 ⊢
    exact (eq_neg_of_add_eq_zero_left h0125).trans (zmod2_neg_self 1)
  have h34 : a34 = 1 := by
    rw [h03, h13, h04, h14] at h0134
    norm_num at h0134 ⊢
    exact (eq_neg_of_add_eq_zero_left h0134).trans (zmod2_neg_self 1)
  have h35 : a35 = 1 := by
    rw [h03, h13, h05, h15] at h0135
    norm_num at h0135 ⊢
    exact (eq_neg_of_add_eq_zero_left h0135).trans (zmod2_neg_self 1)
  intro edge
  rcases edge with ⟨⟨u, v⟩, huv⟩
  fin_cases u <;> fin_cases v
  all_goals norm_num at huv
  all_goals
    simp only [FiniteSixAssignment.value,
      e01, e02, e03, e04, e05, e12, e13, e14, e15,
      e23, e24, e25, e34, e35, e45]
    assumption

/-- The aggregate edge sum is symmetric in its two vertices. -/
theorem edgeColorSum_swap
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) :
    edgeColorSum W u v = edgeColorSum W v u := by
  unfold edgeColorSum
  calc
    (∑ left : Fin 3, ∑ right : Fin 3,
        orderedWeight W u v left right) =
        ∑ right : Fin 3, ∑ left : Fin 3,
          orderedWeight W u v left right := Finset.sum_comm
    _ = ∑ right : Fin 3, ∑ left : Fin 3,
          orderedWeight W v u right left := by
      apply Finset.sum_congr rfl
      intro right _
      apply Finset.sum_congr rfl
      intro left _
      exact orderedWeight_swap W u v left right
    _ = _ := rfl

/-- Package the actual fifteen aggregate sums as the finite record checked
above. -/
def sixEdgeSums (W : WeightsN 6 3 (ZMod 2)) : FiniteSixAssignment :=
  ⟨ edgeColorSum W 0 1, edgeColorSum W 0 2,
    edgeColorSum W 0 3, edgeColorSum W 0 4,
    edgeColorSum W 0 5, edgeColorSum W 1 2,
    edgeColorSum W 1 3, edgeColorSum W 1 4,
    edgeColorSum W 1 5, edgeColorSum W 2 3,
    edgeColorSum W 2 4, edgeColorSum W 2 5,
    edgeColorSum W 3 4, edgeColorSum W 3 5,
    edgeColorSum W 4 5 ⟩

/-- Decoding the concrete record recovers the edge sum at the stored
increasing endpoints. -/
theorem sixEdgeSums_value
    (W : WeightsN 6 3 (ZMod 2)) (edge : SixEdge) :
    (sixEdgeSums W).value edge =
      edgeColorSum W edge.1.1 edge.1.2 := by
  rcases edge with ⟨⟨u, v⟩, huv⟩
  fin_cases u <;> fin_cases v
  all_goals norm_num at huv
  all_goals
    simp_all [sixEdgeSums, FiniteSixAssignment.value,
      e01, e02, e03, e04, e05, e12, e13, e14, e15,
      e23, e24, e25, e34, e35, e45]

/-- Reading the concrete record through `finiteEdgeValue` recovers the
symmetric aggregate sum on any two distinct vertices. -/
theorem finiteEdgeValue_sixEdgeSums_of_ne
    (W : WeightsN 6 3 (ZMod 2)) (u v : V 6) (huv : u ≠ v) :
    finiteEdgeValue (sixEdgeSums W).value u v = edgeColorSum W u v := by
  rw [finiteEdgeValue]
  simp only [huv, ↓reduceDIte]
  unfold sixEdgeOf
  split_ifs with h
  · exact sixEdgeSums_value W ⟨(u, v), h⟩
  · rw [sixEdgeSums_value, edgeColorSum_swap]

/-- The aggregate contraction relation on four named ambient vertices. -/
def EdgeSumRelation (W : WeightsN 6 3 (ZMod 2))
    (p q u v : V 6) : Prop :=
  edgeColorSum W u v +
    edgeColorSum W p u * edgeColorSum W q v +
    edgeColorSum W p v * edgeColorSum W q u = 1

/-- Reversing the residual edge preserves the aggregate relation. -/
theorem EdgeSumRelation.swap_residual
    {W : WeightsN 6 3 (ZMod 2)} {p q u v : V 6}
    (h : EdgeSumRelation W p q u v) :
    EdgeSumRelation W p q v u := by
  unfold EdgeSumRelation at h ⊢
  rw [edgeColorSum_swap W v u]
  simpa only [add_comm, add_left_comm, add_assoc] using h

/-- Repackage the arbitrary-pivot theorem in the named-vertex relation. -/
theorem sixVertex_arbitrary_pivot_relation
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (p q : V 6) (hpq : p ≠ q) (hPivot : edgeColorSum W p q = 1)
    (edge : Fin 6) :
    let σ := moveToZero p
    let q' := pivotPreimage p q
    let pair := FourVertex.endpoint edge
    let u' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.1
    let v' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.2
    EdgeSumRelation W p q (σ u') (σ v') := by
  exact sixVertex_arbitrary_pivot_edgeSum_relation
    W hW p q hpq hPivot edge

/-- The six classified contraction edges enumerate every unordered pair of
vertices disjoint from an arbitrary pivot.  This is a tiny kernel-reduced
index calculation, independent of the edge weights. -/
theorem exists_residual_contraction_edge
    (p q u v : V 6) (hpq : p ≠ q)
    (hpu : p ≠ u) (hpv : p ≠ v)
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v) :
    ∃ edge : Fin 6,
      let σ := moveToZero p
      let q' := pivotPreimage p q
      let pair := FourVertex.endpoint edge
      let u' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.1
      let v' := residualVertex q' (pivotPreimage_ne_zero hpq) pair.2
      (σ u' = u ∧ σ v' = v) ∨ (σ u' = v ∧ σ v' = u) := by
  fin_cases p <;> fin_cases q <;> fin_cases u <;> fin_cases v
  all_goals revert hpq hpu hpv hqu hqv huv
  all_goals decide

/-- Every aggregate assignment coming from a hypothetical six-vertex
solution satisfies all finite pivot relations. -/
theorem hasAllPivotRelations_sixEdgeSums
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W) :
    HasAllPivotRelations (sixEdgeSums W).value := by
  intro pivot residual hDisjoint hPivot
  rcases pivot with ⟨⟨p, q⟩, hpq⟩
  rcases residual with ⟨⟨u, v⟩, huv⟩
  have hpqNe : p ≠ q := ne_of_lt hpq
  have huvNe : u ≠ v := ne_of_lt huv
  rcases hDisjoint with ⟨hpu, hpv, hqu, hqv⟩
  rw [sixEdgeSums_value] at hPivot ⊢
  rw [finiteEdgeValue_sixEdgeSums_of_ne W p u hpu,
    finiteEdgeValue_sixEdgeSums_of_ne W q v hqv,
    finiteEdgeValue_sixEdgeSums_of_ne W p v hpv,
    finiteEdgeValue_sixEdgeSums_of_ne W q u hqu]
  obtain ⟨edge, hForward | hBackward⟩ :=
    exists_residual_contraction_edge
      p q u v hpqNe hpu hpv hqu hqv huvNe
  · have hRelation :=
      sixVertex_arbitrary_pivot_relation W hW p q hpqNe hPivot edge
    dsimp only at hRelation hForward
    rw [hForward.1, hForward.2] at hRelation
    exact hRelation
  · have hRelation := EdgeSumRelation.swap_residual
      (sixVertex_arbitrary_pivot_relation W hW p q hpqNe hPivot edge)
    rw [hBackward.1, hBackward.2] at hRelation
    exact hRelation

/-- Turn an explicitly bijective six-vertex table into a permutation. -/
noncomputable def permOfFunction
    (f : V 6 → V 6) (h : Function.Bijective f) :
    Equiv.Perm (V 6) :=
  Equiv.ofBijective f h

/-- Relabel the unit perfect matching supplied by `EqSystemN` to the
canonical matching `01, 23, 45`. -/
theorem exists_relabel_canonical_unit_matching
    (W : WeightsN 6 3 (ZMod 2))
    (hMatching : EdgeSumUnitMatching W (vertices 6)) :
    ∃ σ : Equiv.Perm (V 6),
      edgeColorSum (relabelWeights W σ) 0 1 = 1 ∧
      edgeColorSum (relabelWeights W σ) 2 3 = 1 ∧
      edgeColorSum (relabelWeights W σ) 4 5 = 1 := by
  have hVertices : vertices 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hVertices] at hMatching
  cases hMatching with
  | pair v S x hx hEdge rest =>
    fin_cases x <;> simp_all
    all_goals cases rest with
      | pair v S y hy hEdgeTwo restTwo =>
        fin_cases y <;> simp_all
        all_goals cases restTwo with
          | pair v S z hz hEdgeThree restThree =>
            fin_cases z <;> simp_all
            all_goals first
              | refine ⟨permOfFunction ![0, 1, 2, 3, 4, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 1, 2, 4, 3, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 1, 2, 5, 3, 4] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 2, 1, 3, 4, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 2, 1, 4, 3, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 2, 1, 5, 3, 4] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 3, 1, 2, 4, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 3, 1, 4, 2, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 3, 1, 5, 2, 4] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 4, 1, 2, 3, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 4, 1, 3, 2, 5] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 4, 1, 5, 2, 3] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 5, 1, 2, 3, 4] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 5, 1, 3, 2, 4] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)
              | refine ⟨permOfFunction ![0, 5, 1, 4, 2, 3] (by decide), ?_⟩ <;>
                  simpa [edgeColorSum_relabelWeights, permOfFunction] using
                    And.intro hEdge (And.intro hEdgeTwo hEdgeThree)

/-- If all fifteen stored aggregate sums are one, the symmetric sum on every
pair of distinct vertices is one. -/
theorem edgeColorSum_one_of_all_sixEdgeSums
    (W : WeightsN 6 3 (ZMod 2))
    (hAll : ∀ edge : SixEdge, (sixEdgeSums W).value edge = 1)
    (u v : V 6) (huv : u ≠ v) :
    edgeColorSum W u v = 1 := by
  calc
    edgeColorSum W u v =
        finiteEdgeValue (sixEdgeSums W).value u v :=
      (finiteEdgeValue_sixEdgeSums_of_ne W u v huv).symm
    _ = 1 := by
      simp [finiteEdgeValue, huv, hAll]

/-- A six-vertex solution with the canonical three unit pivot edges has all
fifteen aggregate edge sums equal to one. -/
theorem all_edgeColorSums_one_of_canonical_matching
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (h01 : edgeColorSum W 0 1 = 1)
    (h23 : edgeColorSum W 2 3 = 1)
    (h45 : edgeColorSum W 4 5 = 1) :
    ∀ u v : V 6, u ≠ v → edgeColorSum W u v = 1 := by
  let assignment := sixEdgeSums W
  have hFinite := all_edges_one_of_canonical_matching_and_relations
    assignment.a01 assignment.a02 assignment.a03 assignment.a04
    assignment.a05 assignment.a12 assignment.a13 assignment.a14
    assignment.a15 assignment.a23 assignment.a24 assignment.a25
    assignment.a34 assignment.a35 assignment.a45
  have hAll : ∀ edge : SixEdge, assignment.value edge = 1 := by
    apply hFinite
    · simpa [assignment, sixEdgeSums, FiniteSixAssignment.value,
        e01] using h01
    · simpa [assignment, sixEdgeSums, FiniteSixAssignment.value,
        e01, e02, e03, e04, e05, e12, e13, e14, e15, e23] using h23
    · simpa [assignment, sixEdgeSums, FiniteSixAssignment.value,
        e01, e02, e03, e04, e05, e12, e13, e14, e15,
        e23, e24, e25, e34, e35, e45] using h45
    · simpa [assignment] using hasAllPivotRelations_sixEdgeSums W hW
  intro u v huv
  exact edgeColorSum_one_of_all_sixEdgeSums W
    (by simpa [assignment] using hAll) u v huv

/-- Every hypothetical `N = 6`, `D = 3` solution has aggregate color sum one
on every edge. -/
theorem sixVertex_all_edgeColorSums_one
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W) :
    ∀ u v : V 6, u ≠ v → edgeColorSum W u v = 1 := by
  obtain ⟨σ, h01, h23, h45⟩ :=
    exists_relabel_canonical_unit_matching W
      (sixVertex_edgeSum_unitMatching W hW)
  let W' := relabelWeights W σ
  have hW' : EqSystemN 6 3 W' := by
    exact relabelWeights_eqSystem W σ hW
  have hAll' :=
    all_edgeColorSums_one_of_canonical_matching W' hW' h01 h23 h45
  intro u v huv
  let u' := σ.symm u
  let v' := σ.symm v
  have huv' : u' ≠ v' := by
    intro hEqual
    apply huv
    have := congrArg σ hEqual
    simpa [u', v'] using this
  have hOne := hAll' u' v' huv'
  calc
    edgeColorSum W u v = edgeColorSum W (σ u') (σ v') := by
      simp [u', v']
    _ = edgeColorSum W' u' v' :=
      (edgeColorSum_relabelWeights W σ u' v').symm
    _ = 1 := hOne

/-- A vertex disjoint from an arbitrary pivot has a unique preimage in the
four-element residual enumeration. -/
theorem exists_arbitrary_residual_index
    (p q u : V 6) (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) :
    ∃ x : V 4,
      let σ := moveToZero p
      let q' := pivotPreimage p q
      σ (residualVertex q' (pivotPreimage_ne_zero hpq) x) = u := by
  let σ := moveToZero p
  let q' := pivotPreimage p q
  let r : V 6 := σ.symm u
  have hr0 : r ≠ 0 := by
    intro hr
    apply hpu
    calc
      p = σ 0 := (moveToZero_zero p).symm
      _ = σ r := congrArg σ hr.symm
      _ = u := by simp [r]
  have hrq : r ≠ q' := by
    intro hr
    apply hqu
    calc
      q = σ q' := (moveToZero_pivotPreimage p q).symm
      _ = σ r := congrArg σ hr.symm
      _ = u := by simp [r]
  have hrMem : r ∈ residualVertices q' := by
    simp [residualVertices, hr0, hrq]
  have hrMap : r ∈ (vertices 4).map
      (residualVertex q' (pivotPreimage_ne_zero hpq)) := by
    rw [vertices_map_residualVertex]
    exact hrMem
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hrMap
  refine ⟨x, ?_⟩
  dsimp only
  calc
    σ (residualVertex q' (pivotPreimage_ne_zero hpq) x) = σ r :=
      congrArg σ hx
    _ = u := by simp [r]

/-- Three non-pivot ambient vertices lift to three distinct residual
indices. -/
theorem exists_three_arbitrary_residual_indices
    (p q u v w : V 6)
    (hpq : p ≠ q)
    (hpu : p ≠ u) (hpv : p ≠ v) (hpw : p ≠ w)
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ x y z : V 4,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      let σ := moveToZero p
      let q' := pivotPreimage p q
      σ (residualVertex q' (pivotPreimage_ne_zero hpq) x) = u ∧
      σ (residualVertex q' (pivotPreimage_ne_zero hpq) y) = v ∧
      σ (residualVertex q' (pivotPreimage_ne_zero hpq) z) = w := by
  obtain ⟨x, hx⟩ := exists_arbitrary_residual_index p q u hpq hpu hqu
  obtain ⟨y, hy⟩ := exists_arbitrary_residual_index p q v hpq hpv hqv
  obtain ⟨z, hz⟩ := exists_arbitrary_residual_index p q w hpq hpw hqw
  let σ := moveToZero p
  let q' := pivotPreimage p q
  have hxy : x ≠ y := by
    intro h
    apply huv
    rw [← hx, ← hy, h]
  have hxz : x ≠ z := by
    intro h
    apply huw
    rw [← hx, ← hz, h]
  have hyz : y ≠ z := by
    intro h
    apply hvw
    rw [← hy, ← hz, h]
  exact ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩

/-- Outside any three distinct vertices of `Fin 6`, two vertices remain and
can be used as a disjoint pivot. -/
theorem exists_pivot_disjoint_from_three
    (u v w : V 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ p q : V 6,
      p ≠ q ∧ p ≠ u ∧ p ≠ v ∧ p ≠ w ∧
      q ≠ u ∧ q ≠ v ∧ q ≠ w := by
  fin_cases u <;> fin_cases v <;> fin_cases w
  all_goals revert huv huw hvw
  all_goals decide

/-- If all six-vertex edge masses are one, the endpoint marginals on any two
different edges incident to the same vertex are different. -/
theorem sixEndpointMarginal_ne_of_all_edgeColorSums_one
    (W : WeightsN 6 3 (ZMod 2)) (hW : EqSystemN 6 3 W)
    (hAll : ∀ a b : V 6, a ≠ b → edgeColorSum W a b = 1)
    (u v w : V 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    sixEndpointMarginal W u v ≠ sixEndpointMarginal W u w := by
  obtain ⟨p, q, hpq, hpu, hpv, hpw, hqu, hqv, hqw⟩ :=
    exists_pivot_disjoint_from_three u v w huv huw hvw
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ :=
    exists_three_arbitrary_residual_indices p q u v w hpq
      hpu hpv hpw hqu hqv hqw huv huw hvw
  obtain ⟨permutation, hPermutation, hMatches⟩ :=
    sixVertex_arbitrary_contraction_support_classification
      W hW p q hpq (hAll p q hpq)
  have hRigid := matches_incidentMarginals_ne
    (arbitraryReducedWeights W p q hpq) permutation
    hPermutation hMatches x y z hxy hxz hyz
  have hMarginalY := fourEndpointMarginal_arbitraryReducedWeights
    W p q hpq x y hxy (by simpa [hy] using hAll p v hpv)
      (by simpa [hy] using hAll q v hqv)
  have hMarginalZ := fourEndpointMarginal_arbitraryReducedWeights
    W p q hpq x z hxz (by simpa [hz] using hAll p w hpw)
      (by simpa [hz] using hAll q w hqw)
  intro hEqual
  apply hRigid
  rw [hMarginalY, hMarginalZ]
  funext color
  simp only [hx, hy, hz]
  rw [congrFun hEqual color]

/-- A three-bit `ZMod 2` vector of odd parity. -/
def OddMarginal :=
  { marginal : Fin 3 → ZMod 2 // (∑ color, marginal color) = 1 }

deriving instance Fintype for OddMarginal

/-- There are exactly four odd vectors in `ZMod 2 ^ 3`. -/
theorem oddMarginal_card : Fintype.card OddMarginal = 4 := by
  decide

/-- Enumerate the five nonzero vertices of `Fin 6`. -/
def nonzeroSixVertex (index : Fin 5) : V 6 :=
  ⟨index.val + 1, by omega⟩

theorem nonzeroSixVertex_injective :
    Function.Injective nonzeroSixVertex := by
  intro first second hEqual
  have hVal := congrArg Fin.val hEqual
  apply Fin.ext
  simp only [nonzeroSixVertex] at hVal
  omega

/-- Five pairwise distinct odd endpoint marginals cannot exist. -/
theorem no_eqSystem_six_three_zmod2 :
    ¬ ∃ W : WeightsN 6 3 (ZMod 2), EqSystemN 6 3 W := by
  rintro ⟨W, hW⟩
  have hAll := sixVertex_all_edgeColorSums_one W hW
  let marginals : Fin 5 → OddMarginal := fun index =>
    ⟨sixEndpointMarginal W 0 (nonzeroSixVertex index), by
      change profileTotal W (nonzeroSixVertex index) 0 = 1
      rw [profileTotal_eq_edgeColorSum]
      exact hAll (nonzeroSixVertex index) 0 (by
        intro h
        have := congrArg Fin.val h
        simp [nonzeroSixVertex] at this)⟩
  have hInjective : Function.Injective marginals := by
    intro first second hEqual
    by_contra hne
    have hVertices :
        nonzeroSixVertex first ≠ nonzeroSixVertex second := by
      intro h
      exact hne (nonzeroSixVertex_injective h)
    have hMarginals := sixEndpointMarginal_ne_of_all_edgeColorSums_one
      W hW hAll 0 (nonzeroSixVertex first) (nonzeroSixVertex second)
      (by
        intro h
        have := congrArg Fin.val h
        simp [nonzeroSixVertex] at this)
      (by
        intro h
        have := congrArg Fin.val h
        simp [nonzeroSixVertex] at this)
      hVertices
    exact hMarginals (congrArg Subtype.val hEqual)
  have hCard := Fintype.card_le_of_injective marginals hInjective
  rw [Fintype.card_fin, oddMarginal_card] at hCard
  omega

/-- Public short name matching the six-vertex base theorem required by the
general contraction iteration. -/
theorem no_eqSystem_zmod2 :
    ¬ ∃ W : WeightsN 6 3 (ZMod 2), EqSystemN 6 3 W :=
  no_eqSystem_six_three_zmod2

end QuantumLean


/-! ## Inlined module: QuantumLean.Conclusion -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Final characteristic-two obstruction

This module joins the kernel-checked six-vertex base to the general
`N -> N - 2` contraction iteration.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- No three-color solution over `ZMod 2` exists at any even number of
vertices at least six. -/
theorem no_eqSystem_even_zmod2
    {N : Nat} (hEven : Even N) (hSix : 6 ≤ N) :
    ¬ ∃ W : WeightsN N 3 (ZMod 2), EqSystemN N 3 W :=
  no_eqSystem_zmod2_of_no_six no_eqSystem_zmod2 hEven hSix

theorem no_eqSystem_eight_three_zmod2 :
    ¬ ∃ W : WeightsN 8 3 (ZMod 2), EqSystemN 8 3 W :=
  no_eqSystem_even_zmod2 (by decide) (by decide)

theorem no_eqSystem_ten_three_zmod2 :
    ¬ ∃ W : WeightsN 10 3 (ZMod 2), EqSystemN 10 3 W :=
  no_eqSystem_even_zmod2 (by decide) (by decide)

end QuantumLean


/-! ## Inlined module: QuantumLean.ColorRestriction -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Restricting an equation system to three colours

If `3 ≤ D`, the first three colours embed injectively in `Fin D`.  Restricting
all edge labels and all vertex colourings along this embedding turns every
`D`-colour solution into a three-colour solution over the same semiring.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Keep only the first three colours of a `D`-colour weight assignment. -/
def restrictToThreeColors
    {α : Type} {N D : Nat} (hThree : 3 ≤ D)
    (W : WeightsN N D α) : WeightsN N 3 α :=
  fun edge => W ⟨edge.u, edge.v,
    Fin.castLE hThree edge.i, Fin.castLE hThree edge.j⟩

/-- Embed a three-colour vertex colouring in `D` colours. -/
def embedThreeColoring
    {N D : Nat} (hThree : 3 ≤ D) (ι : V N → Fin 3) :
    V N → Fin D :=
  fun vertex => Fin.castLE hThree (ι vertex)

theorem pmSumListAux_restrictToThreeColors
    {α : Type} [Semiring α] {N D : Nat} (hThree : 3 ≤ D)
    (W : WeightsN N D α) (ι : V N → Fin 3) :
    ∀ fuel L,
      pmSumListAux (restrictToThreeColors hThree W) ι fuel L =
        pmSumListAux W (embedThreeColoring hThree ι) fuel L := by
  intro fuel
  induction fuel using Nat.twoStepInduction with
  | zero =>
      intro L
      simp [pmSumListAux]
  | one =>
      intro L
      simp [pmSumListAux]
  | more fuel ih _ =>
      intro L
      cases L with
      | nil => simp [pmSumListAux]
      | cons vertex rest =>
          cases rest with
          | nil => simp [pmSumListAux]
          | cons partner tail =>
              simp [pmSumListAux, restrictToThreeColors,
                embedThreeColoring, mkEdge, ih]

theorem pmSumList_restrictToThreeColors
    {α : Type} [Semiring α] {N D : Nat} (hThree : 3 ≤ D)
    (W : WeightsN N D α) (ι : V N → Fin 3) (L : List (V N)) :
    pmSumList (restrictToThreeColors hThree W) ι L =
      pmSumList W (embedThreeColoring hThree ι) L := by
  exact pmSumListAux_restrictToThreeColors hThree W ι L.length L

theorem pmSumN_restrictToThreeColors
    {α : Type} [Semiring α] {N D : Nat} (hThree : 3 ≤ D)
    (W : WeightsN N D α) (ι : V N → Fin 3) :
    pmSumN N 3 (restrictToThreeColors hThree W) ι =
      pmSumN N D W (embedThreeColoring hThree ι) := by
  exact pmSumList_restrictToThreeColors hThree W ι (vertices N)

theorem allEqual_embedThreeColoring_iff
    {N D : Nat} (hThree : 3 ≤ D) (ι : V N → Fin 3) :
    allEqual (embedThreeColoring hThree ι) ↔ allEqual ι := by
  rw [allEqual_iff_forall_eq, allEqual_iff_forall_eq]
  constructor
  · intro h u v
    exact Fin.castLE_injective hThree (h u v)
  · intro h u v
    exact congrArg (Fin.castLE hThree) (h u v)

/-- Every `D`-colour solution with `D ≥ 3` restricts to a three-colour
solution. -/
theorem EqSystemN.restrictToThreeColors
    {α : Type} [Semiring α] {N D : Nat} {W : WeightsN N D α}
    (hW : EqSystemN N D W) (hThree : 3 ≤ D) :
    EqSystemN N 3 (restrictToThreeColors hThree W) := by
  intro ι
  rw [pmSumN_restrictToThreeColors, hW (embedThreeColoring hThree ι)]
  by_cases hEqual : allEqual ι
  · have hEmbedded : allEqual (embedThreeColoring hThree ι) :=
      (allEqual_embedThreeColoring_iff hThree ι).2 hEqual
    simp [hEqual, hEmbedded]
  · have hEmbedded : ¬ allEqual (embedThreeColoring hThree ι) := by
      intro h
      exact hEqual ((allEqual_embedThreeColoring_iff hThree ι).1 h)
    simp [hEqual, hEmbedded]

end QuantumLean


/-! ## Inlined module: QuantumLean.ParityBridge -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Mapping equation systems along semiring homomorphisms

Perfect-matching sums are polynomials with natural coefficients in the edge
weights.  Consequently every semiring homomorphism maps a solution to a
solution.  The integer parity bridge is the specialization `ℤ → ZMod 2`.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- Apply a semiring homomorphism pointwise to all edge weights. -/
def mapWeights {α β : Type} [Semiring α] [Semiring β]
    {N D : Nat} (f : α →+* β) (W : WeightsN N D α) : WeightsN N D β :=
  fun edge => f (W edge)

theorem pmSumListAux_mapWeights
    {α β : Type} [Semiring α] [Semiring β]
    {N D : Nat} (f : α →+* β) (W : WeightsN N D α)
    (ι : V N → Fin D) :
    ∀ fuel L,
      pmSumListAux (mapWeights f W) ι fuel L =
        f (pmSumListAux W ι fuel L) := by
  intro fuel
  induction fuel using Nat.twoStepInduction with
  | zero =>
      intro L
      simp [pmSumListAux]
  | one =>
      intro L
      simp [pmSumListAux]
  | more fuel ih _ =>
      intro L
      cases L with
      | nil => simp [pmSumListAux]
      | cons vertex rest =>
          cases rest with
          | nil => simp [pmSumListAux]
          | cons partner tail =>
              simp only [pmSumListAux, List.map_cons, List.sum_cons]
              rw [map_add, map_mul]
              rw [map_list_sum f]
              simp only [mapWeights, ih]
              congr 1
              apply congrArg List.sum
              rw [List.map_map]
              apply List.map_congr_left
              intro u hu
              simp [Function.comp_apply, ih]

theorem pmSumList_mapWeights
    {α β : Type} [Semiring α] [Semiring β]
    {N D : Nat} (f : α →+* β) (W : WeightsN N D α)
    (ι : V N → Fin D) (L : List (V N)) :
    pmSumList (mapWeights f W) ι L = f (pmSumList W ι L) := by
  exact pmSumListAux_mapWeights f W ι L.length L

theorem pmSumN_mapWeights
    {α β : Type} [Semiring α] [Semiring β]
    {N D : Nat} (f : α →+* β) (W : WeightsN N D α)
    (ι : V N → Fin D) :
    pmSumN N D (mapWeights f W) ι = f (pmSumN N D W ι) := by
  exact pmSumList_mapWeights f W ι (vertices N)

/-- Equation systems are preserved by every semiring homomorphism. -/
theorem EqSystemN.mapWeights
    {α β : Type} [Semiring α] [Semiring β]
    {N D : Nat} {W : WeightsN N D α}
    (hW : EqSystemN N D W) (f : α →+* β) :
    EqSystemN N D (mapWeights f W) := by
  intro ι
  rw [pmSumN_mapWeights, hW ι]
  by_cases hEqual : allEqual ι
  · simp [hEqual]
  · simp [hEqual]

/-- Reduce every integer edge weight modulo two. -/
def parityWeights {N D : Nat} (W : WeightsN N D ℤ) :
    WeightsN N D (ZMod 2) :=
  mapWeights (Int.castRingHom (ZMod 2)) W

/-- Every integer solution gives a solution over `ZMod 2`. -/
theorem EqSystemN.parity
    {N D : Nat} {W : WeightsN N D ℤ}
    (hW : EqSystemN N D W) :
    EqSystemN N D (parityWeights W) := by
  exact EqSystemN.mapWeights hW (Int.castRingHom (ZMod 2))

end QuantumLean


/-! ## Inlined module: QuantumLean.IntegerConclusion -/

/-
Copyright 2026 The quantum-lean contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Final integer and trinary-integer conclusions

This module joins colour restriction, reduction modulo two, the characteristic-
two contraction, and the six-vertex base.  It also exposes the twelve exact
nonexistence propositions corresponding to the six integer and six
trinary-integer declarations in Formal Conjectures.
-/

open MonochromaticQuantumGraph

namespace QuantumLean

/-- The general integer obstruction: every even `N ≥ 6` and every `D ≥ 3`. -/
theorem no_eqSystem_even_integer
    {N D : Nat} (hSix : 6 ≤ N) (hEven : Even N) (hThree : 3 ≤ D) :
    ¬ ∃ W : WeightsN N D ℤ, EqSystemN N D W := by
  rintro ⟨W, hW⟩
  apply no_eqSystem_even_zmod2 hEven hSix
  let WThree : WeightsN N 3 ℤ := restrictToThreeColors hThree W
  let WParity : WeightsN N 3 (ZMod 2) := parityWeights WThree
  refine ⟨WParity, ?_⟩
  exact EqSystemN.parity
    (EqSystemN.restrictToThreeColors hW hThree)

/-- The quantified integer statement appearing in Formal Conjectures. -/
theorem eqSystem_no_solution_ge6_ge3_int :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℤ, EqSystemN N D W := by
  intro N D hSix hEven hThree
  exact no_eqSystem_even_integer hSix hEven hThree

theorem eqSystem6_no_solution_d3_int :
    ¬ ∃ W : WeightsN 6 3 ℤ, EqSystemN 6 3 W :=
  no_eqSystem_even_integer (by decide) (by decide) (by decide)

theorem eqSystem6_no_solution_d5_int :
    ¬ ∃ W : WeightsN 6 5 ℤ, EqSystemN 6 5 W :=
  no_eqSystem_even_integer (by decide) (by decide) (by decide)

theorem eqSystem6_no_solution_ge3_int :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℤ, EqSystemN 6 D W := by
  intro D hThree
  exact no_eqSystem_even_integer (by decide) (by decide) hThree

theorem eqSystem8_no_solution_d3_int :
    ¬ ∃ W : WeightsN 8 3 ℤ, EqSystemN 8 3 W :=
  no_eqSystem_even_integer (by decide) (by decide) (by decide)

theorem eqSystem10_no_solution_d3_int :
    ¬ ∃ W : WeightsN 10 3 ℤ, EqSystemN 10 3 W :=
  no_eqSystem_even_integer (by decide) (by decide) (by decide)

theorem eqSystem6_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 6 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 6 3 W := by
  rintro ⟨W, _, hW⟩
  exact eqSystem6_no_solution_d3_int ⟨W, hW⟩

theorem eqSystem6_no_solution_d5_trinary_int :
    ¬ ∃ W : WeightsN 6 5 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 6 5 W := by
  rintro ⟨W, _, hW⟩
  exact eqSystem6_no_solution_d5_int ⟨W, hW⟩

theorem eqSystem6_no_solution_ge3_trinary_int :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℤ,
          (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
            EqSystemN 6 D W := by
  intro D hThree
  rintro ⟨W, _, hW⟩
  exact eqSystem6_no_solution_ge3_int D hThree ⟨W, hW⟩

theorem eqSystem8_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 8 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 8 3 W := by
  rintro ⟨W, _, hW⟩
  exact eqSystem8_no_solution_d3_int ⟨W, hW⟩

theorem eqSystem10_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 10 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 10 3 W := by
  rintro ⟨W, _, hW⟩
  exact eqSystem10_no_solution_d3_int ⟨W, hW⟩

theorem eqSystem_no_solution_ge6_ge3_trinary_int :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℤ,
          (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
            EqSystemN N D W := by
  intro N D hSix hEven hThree
  rintro ⟨W, _, hW⟩
  exact eqSystem_no_solution_ge6_ge3_int
    N D hSix hEven hThree ⟨W, hW⟩

end QuantumLean


/-! # Twelve final theorem checks and axiom audits -/
