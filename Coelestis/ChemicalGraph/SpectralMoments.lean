import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Matrix.Spectrum
import Conjectures.Mohar.General.GraphMoments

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
    (G.adjMatrix α ^ k) i j = Fintype.card {p : G.Walk i j | p.length = k} :=
  G.adjMatrix_pow_apply_eq_card_walk k i j

/-- CG-14.2. `tr A^k` is the number of closed walks of length `k` (start vertex, walk). -/
theorem trace_adjMatrix_pow_eq_card_closedWalk {α : Type*} [Semiring α] (k : ℕ) :
    (G.adjMatrix α ^ k).trace = Fintype.card (Σ u : V, {p : G.Walk u u | p.length = k}) := by
  simp [Matrix.trace, adjMatrix_pow_apply_eq_card_walk_length, Fintype.card_sigma]

omit [DecidableEq V] in
/-- CG-14.3. `tr A = 0`: a simple graph has no loops. -/
theorem trace_adjMatrix_eq_zero {α : Type*} [Semiring α] : (G.adjMatrix α).trace = 0 :=
  G.trace_adjMatrix α

/-- CG-14.4. `tr A^2 = 2 m`, with `m` the number of edges. -/
theorem trace_adjMatrix_sq {α : Type*} [Semiring α] :
    (G.adjMatrix α ^ 2).trace = 2 * #G.edgeFinset := by
  rw [Matrix.trace, pow_two]
  simp only [Matrix.diag, G.adjMatrix_mul_self_apply_self]
  have hSum := congrArg (Nat.cast (R := α)) G.sum_degrees_eq_twice_card_edges
  push_cast at hSum
  exact hSum

/-- Over `ℕ`, `tr A^3` is the number of ordered triples `(u, v, w)` with `u ~ v ~ w ~ u`. -/
private lemma trace_adjMatrix_cube_nat :
    (G.adjMatrix ℕ ^ 3).trace = #{t : V × V × V |
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1} := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Matrix.trace, pow_three]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diag, Matrix.mul_apply, adjMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hUV : G.Adj u v <;> by_cases hVW : G.Adj v w <;> by_cases hWU : G.Adj w u <;> simp [*]

/-- Each triangle `{a, b, c}` is the vertex set of exactly 6 ordered triangles. -/
private lemma card_ordered_triangles :
    #{t : V × V × V | G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1}
      = 6 * #(G.cliqueFinset 3) := by
  set T := ({t : V × V × V | G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1} :
    Finset (V × V × V))
  have hMap : ∀ t ∈ T, ({t.1, t.2.1, t.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
    rintro ⟨u, v, w⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [mem_cliqueFinset_iff, is3Clique_triple_iff]
    exact ⟨ht.1, ht.2.2.symm, ht.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hMap, Finset.sum_const_nat, mul_comm]
  intro s hs
  rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
  have hFiber : ({t ∈ T | ({t.1, t.2.1, t.2.2} : Finset V) = {a, b, c}} : Finset (V × V × V)) =
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨u, v, w⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, hvw, hwu⟩, hSet⟩
      have hu : u ∈ ({a, b, c} : Finset V) := hSet ▸ by simp
      have hv : v ∈ ({a, b, c} : Finset V) := hSet ▸ by simp
      have hw : w ∈ ({a, b, c} : Finset V) := hSet ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      have hNeUV := huv.ne; have hNeVW := hvw.ne; have hNeWU := hwu.ne
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals
        refine ⟨by simp_all [G.adj_comm], ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
  rw [hFiber]
  have := hab.ne; have := hac.ne; have := hbc.ne
  simp [Finset.card_insert_of_notMem, *, eq_comm]

/-- CG-14.5. `tr A^3 = 6 t`, with `t` the number of triangles (3-cliques). -/
theorem trace_adjMatrix_cube {α : Type*} [Semiring α] :
    (G.adjMatrix α ^ 3).trace = 6 * #(G.cliqueFinset 3) := by
  have hCast : G.adjMatrix α = (G.adjMatrix ℕ).map (Nat.castRingHom α) := by
    ext i j; simp [adjMatrix_apply]
  rw [hCast, ← Matrix.map_pow, Matrix.trace, Matrix.diag_map]
  have hNat := trace_adjMatrix_cube_nat G
  rw [card_ordered_triangles, Matrix.trace] at hNat
  simp only [Function.comp_apply, ← map_sum, hNat]
  simp

/-- CG-14.6. Spectral form: `tr A^k = Σ_i λ_i^k` over the eigenvalues of the real symmetric
adjacency matrix. Reuses FormalChem's `MoharGeneral.trace_adj_pow_eq`. -/
theorem trace_adjMatrix_pow_eq_sum_eigenvalues_pow (hHerm : (G.adjMatrix ℝ).IsHermitian)
    (k : ℕ) : (G.adjMatrix ℝ ^ k).trace = ∑ i, hHerm.eigenvalues i ^ k :=
  MoharGeneral.trace_adj_pow_eq G k

end Coelestis.ChemicalGraph
