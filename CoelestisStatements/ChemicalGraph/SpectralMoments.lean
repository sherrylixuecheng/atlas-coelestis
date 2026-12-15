import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral moments of the adjacency matrix count closed walks (CG-14)

For a finite simple graph `G` (vertices = atoms, edges = bonds of the hydrogen-suppressed
skeleton) with adjacency matrix `A = G.adjMatrix`, the `k`-th spectral moment is `tr A^k`.
The classical facts (textbook form, e.g. Biggs, *Algebraic Graph Theory*, 1974) are:

* CG-14.1 `adjMatrix_pow_apply_eq_card_walk_length`: the entry `(A^k)_ij` is the number of walks
  of length `k` from `i` to `j` (Mathlib `SimpleGraph.Walk`, which may repeat vertices and edges).
* CG-14.2 `trace_adjMatrix_pow_eq_card_closedWalk`: `tr A^k` is the number of closed walks of
  length `k`, i.e. pairs (start vertex `u`, walk of length `k` from `u` back to `u`). A closed walk
  is counted once for every start vertex and every direction, so a ring is not counted once.
* CG-14.3 `trace_adjMatrix_eq_zero`: `tr A = 0` (no loops; zero diagonal).
* CG-14.4 `trace_adjMatrix_sq`: `tr A^2 = 2 m`, `m = |E|` the number of bonds.
* CG-14.5 `trace_adjMatrix_cube`: `tr A^3 = 6 t`, `t` the number of triangles (3-cliques,
  Mathlib `G.cliqueFinset 3`); each triangle gives 3 start vertices times 2 directions.
* CG-14.6 `trace_adjMatrix_pow_eq_sum_eigenvalues_pow`: for the real symmetric `A`, with
  eigenvalues `λ_1, …, λ_n` (Mathlib `Matrix.IsHermitian.eigenvalues`), `tr A^k = Σ_i λ_i^k`.
  Combined with CG-14.2 this is the statement that the spectral moments of a Hückel graph count
  closed walks.

Setting and assumptions: a finite vertex type, simple graphs (no loops, no multiple bonds, no
weights or heteroatom parameters). CG-14.1–14.5 hold over any semiring (`ℕ`, `ℤ`, `ℝ`, …); the
spectral form CG-14.6 is over `ℝ`. The Hermitian hypothesis in CG-14.6 always holds for a simple
graph (`A` is real symmetric); it is a hypothesis only because Mathlib's `eigenvalues` takes the
proof as an argument.

Not covered: closed forms for `tr A^4` and higher moments (which also count back-and-forth
walks and 4-cycles); the walk-generating function `(I - x A)⁻¹`; weighted (heteroatom) Hückel
matrices; spectral moments of other graph matrices (Laplacian, distance); the moment-based
energy bounds of CG-13.

Proof sketch: CG-14.1 is Mathlib's `SimpleGraph.adjMatrix_pow_apply_eq_card_walk`; summing the
diagonal gives CG-14.2. `(A^2)_ii` is the degree of `i`, and the degree sum is `2 m` (Mathlib's
handshake lemma). `tr A^3 = Σ_{u,v,w} A_uv A_vw A_wu` counts ordered triples of mutually adjacent
vertices; grouping them by the underlying 3-set, each triangle `{a, b, c}` receives exactly its 6
orderings. The spectral form diagonalises `A = U D U*` and uses `tr (U D^k U*) = tr D^k`.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- CG-14.1. `(A^k)_ij` is the number of walks of length `k` from `i` to `j`. -/
theorem adjMatrix_pow_apply_eq_card_walk_length {α : Type*} [Semiring α] (k : ℕ) (i j : V) :
    (G.adjMatrix α ^ k) i j = Fintype.card {p : G.Walk i j | p.length = k} := by
  sorry

/-- CG-14.2. `tr A^k` is the number of closed walks of length `k` (start vertex, walk). -/
theorem trace_adjMatrix_pow_eq_card_closedWalk {α : Type*} [Semiring α] (k : ℕ) :
    (G.adjMatrix α ^ k).trace = Fintype.card (Σ u : V, {p : G.Walk u u | p.length = k}) := by
  sorry

omit [DecidableEq V] in
/-- CG-14.3. `tr A = 0`: a simple graph has no loops. -/
theorem trace_adjMatrix_eq_zero {α : Type*} [Semiring α] : (G.adjMatrix α).trace = 0 := by
  sorry

/-- CG-14.4. `tr A^2 = 2 m`, with `m` the number of edges. -/
theorem trace_adjMatrix_sq {α : Type*} [Semiring α] :
    (G.adjMatrix α ^ 2).trace = 2 * #G.edgeFinset := by
  sorry

/-- CG-14.5. `tr A^3 = 6 t`, with `t` the number of triangles (3-cliques). -/
theorem trace_adjMatrix_cube {α : Type*} [Semiring α] :
    (G.adjMatrix α ^ 3).trace = 6 * #(G.cliqueFinset 3) := by
  sorry

/-- CG-14.6. Spectral form: `tr A^k = Σ_i λ_i^k` over the eigenvalues of the real symmetric
adjacency matrix. -/
theorem trace_adjMatrix_pow_eq_sum_eigenvalues_pow (hHerm : (G.adjMatrix ℝ).IsHermitian)
    (k : ℕ) : (G.adjMatrix ℝ ^ k).trace = ∑ i, hHerm.eigenvalues i ^ k := by
  sorry

end Coelestis.ChemicalGraph
