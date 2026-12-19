import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Set.Card

/-!
# Sachs' theorem for the characteristic polynomial (CG-05) — statements

Sachs (1964) expressed every coefficient of the characteristic polynomial of a graph by counting
small subgraphs. In Hückel theory the π-orbital energies of a conjugated hydrocarbon with skeleton
`G` are `α + λ β`, where `λ` runs over the eigenvalues of the adjacency matrix `A` of `G`, so this is
the combinatorial rule for writing down the Hückel secular polynomial `det(x I - A)` from the
structural formula.

Setting. `G` is a finite simple graph (no loops, no multiple bonds, no weights or heteroatom
parameters) on a vertex type `V` with `n = Fintype.card V` vertices; `A = G.adjMatrix R` over any
commutative ring `R` (e.g. `ℤ`), and `(G.adjMatrix R).charpoly = det(x I - A)` is Mathlib's monic
characteristic polynomial.

Definitions (edge-set form).
* A *Sachs subgraph* is recorded by its edge set `S : Finset (Sym2 V)` (`IsSachsSubgraph G S`):
  `S ⊆ E(G)`, every vertex has at most two neighbours in `S` (`sachsNbrs S v`), and the two ends of
  every edge of `S` have the same number of neighbours in `S`. The subgraph is `S` together with
  the vertices it covers, `V(S) = sachsVertices S`; it has no isolated vertices, so the edge set
  determines it. The degree condition says exactly that each connected component is 1-regular
  (a single edge `K₂`) or 2-regular (a cycle of length `≥ 3`), which is Sachs' definition of the
  subgraphs on a vertex subset whose components are edges or cycles.
* `c(S) = sachsComponents S`: the number of connected components of `SimpleGraph.fromEdgeSet S`
  with at least two vertices (the components of the Sachs subgraph; the vertices outside `V(S)`
  are isolated in `fromEdgeSet S` and are not counted).
* `r(S) = sachsCycles S`: the number of those components with at least three vertices, i.e. the
  cycle components (a `K₂` component has two vertices).
* `sachsSubgraphs G`: the finite set of all Sachs subgraphs, the empty one included.

Results.
* CG-05.1 `charpoly_adjMatrix_eq_sum_perm`: the Leibniz expansion
  `det(x I - A) = Σ_σ (-1)^{#cycles(σ)} x^{n - #moved(σ)}` over the permutations `σ` that send each
  moved vertex `i` to a neighbour `σ i`.
* CG-05.2 `sachs_charpoly` (**Sachs' theorem**):
  `det(x I - A) = Σ_{S Sachs} (-1)^{c(S)} 2^{r(S)} x^{n - |V(S)|}`.
* CG-05.3 `sachs_coeff`: for `k ≤ n`, the coefficient `a_k` of `x^{n-k}` is
  `a_k = Σ_{S Sachs, |V(S)| = k} (-1)^{c(S)} 2^{r(S)}` (and `a_0 = 1` from the empty subgraph).
* CG-05.4 `sachs_coeff_one`: `a_1 = 0` (no Sachs subgraph has one vertex).
* CG-05.5 `sachs_coeff_two`: `a_2 = -|E(G)|` (the two-vertex Sachs subgraphs are single edges).
* CG-05.6 `sachs_coeff_three`: `a_3 = -2 · (number of triangles)`, triangles being the 3-cliques
  `G.cliqueFinset 3`.

Not covered: graphs with loops, multiple or weighted edges (heteroatom Hückel parameters `h`, `k`);
the characteristic polynomial of other graph matrices (Laplacian, distance); the corollary that for
forests `a_{2k} = (-1)^k m_k` (the matching polynomial; cf. CG-10) and the Coulson–Rushbrooke and
Kekulé-count consequences (CG-04, CG-06); coefficients `a_k` for `k ≥ 4` in closed form; any
statement about the roots.

Proof sketch. Leibniz: `det(x I - A) = Σ_σ sign σ Π_i (x δ_{σ i, i} - A_{σ i, i})`; since `A` has zero
diagonal, the product is `x^{#fixed} Π_{moved} (-A_{σ i, i})`, which is `(-1)^{#moved} x^{#fixed}` when
every moved `i` has `σ i` adjacent to `i` and `0` otherwise, and `sign σ (-1)^{#moved} = (-1)^{#cycles}`.
Group these permutations by their edge set `{ {i, σ i} : σ i ≠ i }`. That edge set is a Sachs
subgraph whose components are the cycles of `σ` (connectivity in the edge set is "same cycle"), so
its `c`, `r` and `|V|` are the number of cycles, the number of cycles of length `≥ 3`, and the number
of moved vertices. Conversely every Sachs subgraph arises (induction on the number of edges: remove
an isolated edge, or shortcut a path `a - u - b` to the edge `a - b`), and the permutations with a
given edge set are obtained from one of them by reversing any subset of its cycles of length `≥ 3`
(a 2-cycle is its own reverse), which gives `2^{r(S)}` of them. The coefficients `a_1, a_2, a_3` follow
because the Sachs subgraphs with 1, 2, 3 vertices correspond to permutations moving 1 (none), 2
(transpositions along edges) and 3 (3-cycles around triangles, two orientations each) vertices.

Catalogue: CG-05 (Sachs 1964).
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph Polynomial Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Definitions -/

/-- The neighbours of the vertex `v` in the edge set `S`. -/
def sachsNbrs (S : Finset (Sym2 V)) (v : V) : Finset V := univ.filter (fun w => s(v, w) ∈ S)

/-- A *Sachs subgraph* of `G`, recorded by its edge set `S`: the edges lie in `G`, every vertex has
at most two neighbours in `S`, and the two ends of every edge of `S` have equally many neighbours in
`S`. Equivalently, every component of the subgraph spanned by `S` is a single edge `K₂` (1-regular)
or a cycle (2-regular). -/
def IsSachsSubgraph (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ (∀ v, (sachsNbrs S v).card ≤ 2) ∧
    ∀ v w, s(v, w) ∈ S → (sachsNbrs S v).card = (sachsNbrs S w).card

/-- The finite set of all Sachs subgraphs of `G` (the empty one included). -/
noncomputable def sachsSubgraphs (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact univ.filter (IsSachsSubgraph G)

/-- `V(S)`: the vertices covered by the edges of `S`. -/
def sachsVertices (S : Finset (Sym2 V)) : Finset V := univ.filter (fun v => ∃ e ∈ S, v ∈ e)

/-- `c(S)`: the number of connected components of the graph `fromEdgeSet S` with at least two
vertices, i.e. the components of the subgraph spanned by `S` (isolated vertices not counted). -/
noncomputable def sachsComponents (S : Finset (Sym2 V)) : ℕ :=
  {C : (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent | 2 ≤ C.supp.ncard}.ncard

/-- `r(S)`: the number of connected components of `fromEdgeSet S` with at least three vertices;
for a Sachs subgraph these are its cycles. -/
noncomputable def sachsCycles (S : Finset (Sym2 V)) : ℕ :=
  {C : (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent | 3 ≤ C.supp.ncard}.ncard

/-! ### Statements -/

/-- The edges traversed by a permutation: `{i, σ i}` for every vertex `i` it moves. -/
def permEdges (σ : Perm V) : Finset (Sym2 V) := σ.support.image (fun i => s(i, σ i))

/-- **Leibniz expansion of the characteristic polynomial over edge permutations.**
`det(x I - A) = Σ_σ (-1)^{(number of cycles of σ)} x^{n - (number of moved vertices)}`, the sum over
the permutations `σ` of the vertices that move every moved vertex `i` to a neighbour `σ i` of `i`
(so each nontrivial cycle of `σ` runs along an edge `K₂` or along a cycle of `G`). -/
theorem charpoly_adjMatrix_eq_sum_perm {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly =
      ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ i, σ i ≠ i → G.Adj (σ i) i),
        C ((-1 : R) ^ Multiset.card σ.cycleType) * X ^ (Fintype.card V - σ.support.card) := by
  sorry

/-- The cycles of `σ₀` of length at least three (as cycle factors `σ₀.cycleOf x`). -/
def longCycles (σ₀ : Perm V) : Finset (Perm V) :=
  (σ₀.support.filter (fun x => σ₀ (σ₀ x) ≠ x)).image σ₀.cycleOf

/-- Formalization result · The permutation fiber has size two to the number of long cycles. -/
theorem card_filter_permEdges_eq (σ₀ : Perm V) :
    (univ.filter (fun σ : Perm V => permEdges σ = permEdges σ₀)).card =
      2 ^ (longCycles σ₀).card := by
  sorry

/-- Formalization result · Loopless degree-compatible edge sets of maximum degree two admit a permutation. -/
theorem exists_perm_permEdges_eq_aux (n : ℕ) : ∀ S : Finset (Sym2 V), S.card = n →
    (∀ e ∈ S, ¬ e.IsDiag) → (∀ v, (sachsNbrs S v).card ≤ 2) →
    (∀ v w, s(v, w) ∈ S → (sachsNbrs S v).card = (sachsNbrs S w).card) →
    ∃ σ : Perm V, permEdges σ = S := by
  sorry

/-- **Sachs' theorem** (1964). The characteristic polynomial `det(x I - A)` of the adjacency
matrix of a finite simple graph `G` on `n` vertices is the sum, over all Sachs subgraphs `S`
(spanning subgraphs of a vertex subset whose components are single edges or cycles), of
`(-1)^{c(S)} 2^{r(S)} x^{n - |V(S)|}`, where `c(S)` is the number of components and `r(S)` the
number of cycles of `S`. -/
theorem sachs_charpoly {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly = ∑ S ∈ sachsSubgraphs G,
      C ((-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S) *
        X ^ (Fintype.card V - (sachsVertices S).card) := by
  sorry

/-- **Sachs' coefficient formula.** For `k ≤ n`, the coefficient `a_k` of `x^{n-k}` in the
characteristic polynomial is the sum of `(-1)^{c(S)} 2^{r(S)}` over the Sachs subgraphs `S` with
`k` vertices. -/
theorem sachs_coeff {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - k) =
      ∑ S ∈ (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = k),
        (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S := by
  sorry

/-- `a₁ = 0`: the coefficient of `x^{n-1}` vanishes (no Sachs subgraph has one vertex). -/
theorem sachs_coeff_one {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 1) = 0 := by
  sorry

/-- `a₂ = -|E|`: the coefficient of `x^{n-2}` is minus the number of edges (the Sachs subgraphs
with two vertices are the single edges, each with `c = 1`, `r = 0`). -/
theorem sachs_coeff_two {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 2) = -(G.edgeFinset.card : R) := by
  sorry

/-- `a₃ = -2 · (number of triangles)`: the Sachs subgraphs with three vertices are the
triangles, each with `c = 1`, `r = 1`. Triangles are the 3-cliques `G.cliqueFinset 3`. -/
theorem sachs_coeff_three {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 3) =
      -2 * ((G.cliqueFinset 3).card : R) := by
  sorry

end Coelestis.ChemicalGraph
