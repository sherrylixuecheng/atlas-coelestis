import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Set.Card

/-!
# Sachs' theorem for the characteristic polynomial (CG-05)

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

/-! ### Permutations along edges -/

omit [Fintype V] [DecidableEq V] in
private lemma perm_apply_inv (σ : Perm V) (x : V) : σ (σ⁻¹ x) = x := (Perm.inv_eq_iff_eq.mp rfl).symm

omit [Fintype V] [DecidableEq V] in
private lemma perm_inv_apply (σ : Perm V) (x : V) : σ⁻¹ (σ x) = x := Perm.inv_eq_iff_eq.mpr rfl

/-- The edges traversed by a permutation: `{i, σ i}` for every vertex `i` it moves. -/
def permEdges (σ : Perm V) : Finset (Sym2 V) := σ.support.image (fun i => s(i, σ i))

lemma mem_permEdges {σ : Perm V} {v w : V} :
    s(v, w) ∈ permEdges σ ↔ (σ v = w ∧ σ v ≠ v) ∨ (σ w = v ∧ σ w ≠ w) := by
  simp only [permEdges, Finset.mem_image, Perm.mem_support, Sym2.eq_iff]
  constructor
  · rintro ⟨i, hi, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨rfl, hi⟩
    · exact Or.inr ⟨rfl, hi⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨v, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨w, h, Or.inr ⟨rfl, rfl⟩⟩

lemma ne_of_mem_permEdges {σ : Perm V} {v w : V} (h : s(v, w) ∈ permEdges σ) : σ v ≠ v := by
  rcases mem_permEdges.1 h with ⟨_, h2⟩ | ⟨hw, h2⟩
  · exact h2
  · intro hv
    have hwv : w = v := σ.injective (hw.trans hv.symm)
    rw [hwv] at h2
    exact h2 hv

private lemma permEdges_inv_subset (σ : Perm V) : permEdges σ⁻¹ ⊆ permEdges σ := by
  intro e
  refine Sym2.ind (fun v w => ?_) e
  intro he
  rw [mem_permEdges] at he ⊢
  rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
  · right
    rw [← h, perm_apply_inv]
    exact ⟨rfl, fun e => h' e.symm⟩
  · left
    rw [← h, perm_apply_inv]
    exact ⟨rfl, fun e => h' e.symm⟩

lemma permEdges_inv (σ : Perm V) : permEdges σ⁻¹ = permEdges σ :=
  subset_antisymm (permEdges_inv_subset σ) (by simpa using permEdges_inv_subset σ⁻¹)

/-- **Leibniz expansion of the characteristic polynomial over edge permutations.**
`det(x I - A) = Σ_σ (-1)^{(number of cycles of σ)} x^{n - (number of moved vertices)}`, the sum over
the permutations `σ` of the vertices that move every moved vertex `i` to a neighbour `σ i` of `i`
(so each nontrivial cycle of `σ` runs along an edge `K₂` or along a cycle of `G`). -/
theorem charpoly_adjMatrix_eq_sum_perm {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly =
      ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ i, σ i ≠ i → G.Adj (σ i) i),
        C ((-1 : R) ^ Multiset.card σ.cycleType) * X ^ (Fintype.card V - σ.support.card) := by
  rw [Matrix.charpoly, Matrix.det_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i, (G.adjMatrix R).charmatrix (σ i) i =
      X ^ (Fintype.card V - σ.support.card) *
        ∏ i ∈ σ.support, (-C (G.adjMatrix R (σ i) i)) := by
    have h1 : ∀ i, (G.adjMatrix R).charmatrix (σ i) i =
        if σ i = i then X else -C (G.adjMatrix R (σ i) i) := by
      intro i
      split_ifs with h
      · rw [h, Matrix.charmatrix_apply_eq, adjMatrix_apply, ite_eq_right (G.irrefl), map_zero,
          sub_zero]
      · exact Matrix.charmatrix_apply_ne _ _ _ h
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_ite, Finset.prod_const]
    congr 2
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun i => σ i = i)
    rw [Finset.card_univ] at this
    have hs : (univ.filter fun i => ¬σ i = i) = σ.support := rfl
    rw [hs] at this
    omega
  rw [hprod, Units.smul_def, zsmul_eq_mul, Perm.sign_of_cycleType, Perm.sum_cycleType]
  split_ifs with hE
  · have : ∏ i ∈ σ.support, (-C (G.adjMatrix R (σ i) i)) = (-1) ^ σ.support.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [adjMatrix_apply, ite_eq_left (hE i (Perm.mem_support.1 hi)), map_one]
    rw [this]
    simp only [map_pow, map_neg, map_one, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [pow_add]
    have h2 : ((-1 : R[X]) ^ σ.support.card) * (-1) ^ σ.support.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination ((-1 : R[X]) ^ Multiset.card σ.cycleType *
      X ^ (Fintype.card V - σ.support.card)) * h2
  · push Not at hE
    obtain ⟨i, hi, hadj⟩ := hE
    rw [Finset.prod_eq_zero (i := i) (Perm.mem_support.2 hi)
      (by rw [adjMatrix_apply, ite_eq_right hadj, map_zero, neg_zero]), mul_zero, mul_zero]


/-! ### Permutations with the same edge set -/

lemma apply_eq_or_of_permEdges_subset {σ τ : Perm V} (h : permEdges σ ⊆ permEdges τ) {x : V}
    (hx : σ x ≠ x) : σ x = τ x ∨ τ (σ x) = x := by
  have := h (mem_permEdges.2 (Or.inl ⟨rfl, hx⟩))
  rcases mem_permEdges.1 this with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1.symm
  · exact Or.inr h1

lemma apply_eq_self_iff_of_permEdges_eq {σ τ : Perm V} (h : permEdges σ = permEdges τ) (x : V) :
    σ x = x ↔ τ x = x := by
  have key : ∀ {σ τ : Perm V}, permEdges σ = permEdges τ → τ x = x → σ x = x := by
    intro σ τ h hτ
    by_contra hσ
    rcases apply_eq_or_of_permEdges_subset h.subset hσ with h1 | h1
    · exact hσ (h1.trans hτ)
    · exact hσ (τ.injective (h1.trans hτ.symm))
  exact ⟨key h.symm, key h⟩

private lemma apply_apply_of_permEdges_eq {σ τ : Perm V} (h : permEdges σ = permEdges τ) {x : V}
    (hx : σ x = τ x) (hlong : τ (τ x) ≠ x) : σ (τ x) = τ (τ x) := by
  have hy : τ (τ x) ≠ τ x := fun e => hlong (by have h1 := τ.injective e; rw [h1, h1])
  have hm : s(τ x, τ (τ x)) ∈ permEdges σ := by
    rw [h]; exact mem_permEdges.2 (Or.inl ⟨rfl, hy⟩)
  rcases mem_permEdges.1 hm with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · exact absurd (σ.injective (h1.trans hx.symm)) hlong

omit [Fintype V] [DecidableEq V] in
private lemma pow_comm_apply (τ : Perm V) (n : ℕ) (y : V) : τ ((τ ^ n) y) = (τ ^ n) (τ y) := by
  rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply]

private lemma apply_pow_of_permEdges_eq {σ τ : Perm V} (h : permEdges σ = permEdges τ) {x : V}
    (hx : σ x = τ x) (hlong : τ (τ x) ≠ x) (n : ℕ) : σ ((τ ^ n) x) = τ ((τ ^ n) x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hl : τ (τ ((τ ^ n) x)) ≠ (τ ^ n) x := by
      intro e
      rw [pow_comm_apply, pow_comm_apply] at e
      exact hlong ((τ ^ n).injective e)
    rw [pow_succ', Perm.mul_apply]
    exact apply_apply_of_permEdges_eq h ih hl

lemma apply_eq_of_sameCycle {σ τ : Perm V} (h : permEdges σ = permEdges τ) {x y : V}
    (hx : σ x = τ x) (hlong : τ (τ x) ≠ x) (hxy : τ.SameCycle x y) : σ y = τ y := by
  obtain ⟨n, -, rfl⟩ := hxy.exists_pow_eq'
  exact apply_pow_of_permEdges_eq h hx hlong n

omit [DecidableEq V] in
lemma sq_apply_ne_of_sameCycle {τ : Perm V} {x y : V} (hxy : τ.SameCycle x y)
    (hlong : τ (τ x) ≠ x) : τ (τ y) ≠ y := by
  obtain ⟨n, -, rfl⟩ := hxy.exists_pow_eq'
  intro e
  rw [pow_comm_apply, pow_comm_apply] at e
  exact hlong ((τ ^ n).injective e)

lemma three_le_card_support_cycleOf_iff {τ : Perm V} {x : V} (hx : τ x ≠ x) :
    3 ≤ (τ.cycleOf x).support.card ↔ τ (τ x) ≠ x := by
  have hc := τ.isCycle_cycleOf hx
  have h2 := (Perm.two_le_card_support_cycleOf_iff (f := τ) (x := x)).2 hx
  have key : (τ.cycleOf x ^ 2) x = τ (τ x) := by
    rw [Perm.cycleOf_pow_apply_self, pow_two, Perm.mul_apply]
  have hcx : τ.cycleOf x x ≠ x := by rwa [Perm.cycleOf_apply_self]
  rw [← key, Ne, ← hc.pow_eq_one_iff' hcx, ← orderOf_dvd_iff_pow_eq_one, hc.orderOf]
  constructor
  · intro h3 hd
    have := Nat.le_of_dvd two_pos hd
    omega
  · intro hnd
    by_contra hlt
    apply hnd
    have h22 : (τ.cycleOf x).support.card = 2 := by omega
    rw [h22]

private lemma cycleOf_inv_apply_eq (τ : Perm V) (x : V) : τ.cycleOf (τ⁻¹ x) = τ.cycleOf x :=
  (Perm.SameCycle.cycleOf_eq (y := τ⁻¹ x)
    (Perm.sameCycle_symm_apply_right.2 (Perm.SameCycle.refl τ x))).symm

/-- Reverse the cycles of `σ₀` that belong to `T` (each such cycle `c` is replaced by `c⁻¹`). -/
private def reverseCycles (σ₀ : Perm V) (T : Finset (Perm V)) : Perm V where
  toFun x := if σ₀.cycleOf x ∈ T then σ₀⁻¹ x else σ₀ x
  invFun x := if σ₀.cycleOf x ∈ T then σ₀ x else σ₀⁻¹ x
  left_inv x := by
    by_cases hx : σ₀.cycleOf x ∈ T
    · simp only [hx, ite_true, cycleOf_inv_apply_eq, perm_apply_inv]
    · simp only [hx, ite_false, Perm.cycleOf_self_apply, perm_inv_apply]
  right_inv x := by
    by_cases hx : σ₀.cycleOf x ∈ T
    · simp only [hx, ite_true, Perm.cycleOf_self_apply, perm_inv_apply]
    · simp only [hx, ite_false, cycleOf_inv_apply_eq, perm_apply_inv]

lemma reverseCycles_apply (σ₀ : Perm V) (T : Finset (Perm V)) (x : V) :
    reverseCycles σ₀ T x = if σ₀.cycleOf x ∈ T then σ₀⁻¹ x else σ₀ x := rfl

lemma permEdges_reverseCycles (σ₀ : Perm V) (T : Finset (Perm V)) :
    permEdges (reverseCycles σ₀ T) = permEdges σ₀ := by
  set Φ := reverseCycles σ₀ T
  have h1 : ∀ v w, Φ v = w → Φ v ≠ v → s(v, w) ∈ permEdges σ₀ := by
    intro v w hw hv
    rw [reverseCycles_apply] at hw hv
    split_ifs at hw hv with hc
    · subst hw
      refine mem_permEdges.2 (Or.inr ⟨perm_apply_inv _ _, ?_⟩)
      rw [perm_apply_inv]; exact fun e => hv e.symm
    · exact mem_permEdges.2 (Or.inl ⟨hw, hv⟩)
  have h2 : ∀ v w, σ₀ v = w → σ₀ v ≠ v → s(v, w) ∈ permEdges Φ := by
    intro v w hw hv
    by_cases hc : σ₀.cycleOf v ∈ T
    · have hcw : σ₀.cycleOf w ∈ T := by rw [← hw, Perm.cycleOf_self_apply]; exact hc
      have hΦ : Φ w = v := by rw [reverseCycles_apply, ite_eq_left hcw, ← hw, perm_inv_apply]
      exact mem_permEdges.2 (Or.inr ⟨hΦ, by rw [hΦ, ← hw]; exact fun e => hv e.symm⟩)
    · have hΦ : Φ v = w := by rw [reverseCycles_apply, ite_eq_right hc, hw]
      exact mem_permEdges.2 (Or.inl ⟨hΦ, by rw [hΦ, ← hw]; exact hv⟩)
  ext e
  refine Sym2.ind (fun v w => ?_) e
  constructor
  · intro he
    rcases mem_permEdges.1 he with ⟨hw, hv⟩ | ⟨hw, hv⟩
    · exact h1 v w hw hv
    · rw [Sym2.eq_swap]; exact h1 w v hw hv
  · intro he
    rcases mem_permEdges.1 he with ⟨hw, hv⟩ | ⟨hw, hv⟩
    · exact h2 v w hw hv
    · rw [Sym2.eq_swap]; exact h2 w v hw hv

/-- The cycles of `σ₀` of length at least three (as cycle factors `σ₀.cycleOf x`). -/
def longCycles (σ₀ : Perm V) : Finset (Perm V) :=
  (σ₀.support.filter (fun x => σ₀ (σ₀ x) ≠ x)).image σ₀.cycleOf

theorem card_filter_permEdges_eq (σ₀ : Perm V) :
    (univ.filter (fun σ : Perm V => permEdges σ = permEdges σ₀)).card =
      2 ^ (longCycles σ₀).card := by
  classical
  have hsub : ∀ T₁ T₂ : Finset (Perm V), T₁ ⊆ longCycles σ₀ →
      reverseCycles σ₀ T₁ = reverseCycles σ₀ T₂ → T₁ ⊆ T₂ := by
    intro T₁ T₂ hT₁ hΦ c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hT₁ hc)
    rw [Finset.mem_filter] at hx
    by_contra hc2
    have := congrArg (fun f : Perm V => f x) hΦ
    simp only [reverseCycles_apply, ite_eq_left hc, ite_eq_right hc2] at this
    apply hx.2
    rw [← this, perm_apply_inv]
  have himage : univ.filter (fun σ : Perm V => permEdges σ = permEdges σ₀) =
      (longCycles σ₀).powerset.image (reverseCycles σ₀) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · intro h
      refine ⟨(longCycles σ₀).filter
        (fun c => ∃ z, σ₀.cycleOf z = c ∧ σ₀ z ≠ z ∧ σ z ≠ σ₀ z), Finset.filter_subset _ _, ?_⟩
      ext x
      symm
      rw [reverseCycles_apply]
      by_cases hx : σ₀ x = x
      · have hσx : σ x = x := (apply_eq_self_iff_of_permEdges_eq h x).2 hx
        have hix : σ₀⁻¹ x = x := Perm.inv_eq_iff_eq.2 hx.symm
        split_ifs <;> simp [hσx, hix, hx]
      have hσx : σ x ≠ x := fun e => hx ((apply_eq_self_iff_of_permEdges_eq h x).1 e)
      have hor : σ x = σ₀ x ∨ σ x = σ₀⁻¹ x := by
        rcases apply_eq_or_of_permEdges_subset h.subset hσx with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Perm.eq_inv_iff_eq.2 h1)
      by_cases hl : σ₀ (σ₀ x) = x
      · have hix : σ₀⁻¹ x = σ₀ x := Perm.inv_eq_iff_eq.2 hl.symm
        rw [hix] at hor ⊢
        split_ifs <;> rcases hor with h1 | h1 <;> exact h1
      have hmem : σ₀.cycleOf x ∈ longCycles σ₀ :=
        Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Perm.mem_support.2 hx, hl⟩, rfl⟩
      split_ifs with hc
      · obtain ⟨-, z, hz, hzm, hσz⟩ := Finset.mem_filter.1 hc
        have hzx : σ₀.SameCycle z x := by
          rw [Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.2 hzm)
            (Perm.mem_support.2 hx), hz]
        have hσzm : σ z ≠ z := fun e => hzm ((apply_eq_self_iff_of_permEdges_eq h z).1 e)
        have hσz' : σ z = σ₀⁻¹ z := by
          rcases apply_eq_or_of_permEdges_subset h.subset hσzm with h1 | h1
          · exact absurd h1 hσz
          · exact Perm.eq_inv_iff_eq.2 h1
        have hlz : σ₀ (σ₀ z) ≠ z := sq_apply_ne_of_sameCycle hzx.symm hl
        have hlz' : σ₀⁻¹ (σ₀⁻¹ z) ≠ z := by
          intro e
          have e2 := congrArg (fun y => σ₀ (σ₀ y)) e
          simp only [perm_apply_inv] at e2
          exact hlz e2.symm
        exact apply_eq_of_sameCycle (h.trans (permEdges_inv σ₀).symm) hσz' hlz'
          (Perm.sameCycle_inv.2 hzx)
      · rcases hor with h1 | h1
        · exact h1
        · refine absurd (Finset.mem_filter.2 ⟨hmem, x, rfl, hx, ?_⟩) hc
          rw [h1]; intro e; apply hl
          rw [← e, perm_apply_inv]
    · rintro ⟨T, -, rfl⟩
      exact permEdges_reverseCycles σ₀ T
  rw [himage, Finset.card_image_of_injOn, Finset.card_powerset]
  intro T₁ hT₁ T₂ hT₂ hΦ
  exact subset_antisymm (hsub T₁ T₂ (Finset.mem_powerset.1 hT₁) hΦ)
    (hsub T₂ T₁ (Finset.mem_powerset.1 hT₂) hΦ.symm)


/-! ### Sachs data of the edge set of a permutation -/

lemma sachsVertices_permEdges (σ : Perm V) : sachsVertices (permEdges σ) = σ.support := by
  ext v
  simp only [sachsVertices, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_support]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    rw [Perm.mem_support] at hi
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hi
    · exact fun e => hi (σ.injective e)
  · intro hv
    exact ⟨s(v, σ v), mem_permEdges.2 (Or.inl ⟨rfl, hv⟩), Sym2.mem_mk_left _ _⟩

lemma reachable_permEdges_iff (σ : Perm V) (x y : V) :
    (fromEdgeSet (permEdges σ : Set (Sym2 V))).Reachable x y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Perm.SameCycle.refl σ x
    | tail _ hadj ih =>
      rw [fromEdgeSet_adj] at hadj
      rcases mem_permEdges.1 (Finset.mem_coe.1 hadj.1) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [← h1]; exact Perm.sameCycle_apply_right.2 ih
      · rw [← h1] at ih; exact Perm.sameCycle_apply_right.1 ih
  · intro h
    have key : ∀ n : ℕ,
        (fromEdgeSet (permEdges σ : Set (Sym2 V))).Reachable x ((σ ^ n) x) := by
      intro n
      induction n with
      | zero => exact Reachable.refl _
      | succ n ih =>
        refine ih.trans ?_
        rw [pow_succ', Perm.mul_apply]
        by_cases hz : σ ((σ ^ n) x) = (σ ^ n) x
        · rw [hz]
        · exact Adj.reachable ((fromEdgeSet_adj _).2
            ⟨mem_permEdges.2 (Or.inl ⟨rfl, hz⟩), fun e => hz e.symm⟩)
    obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
    exact key n

lemma ncard_supp_permEdges (σ : Perm V) (y : V) :
    ((fromEdgeSet (permEdges σ : Set (Sym2 V))).connectedComponentMk y).supp.ncard =
      if σ y = y then 1 else (σ.cycleOf y).support.card := by
  split_ifs with hy
  · rw [Set.ncard_eq_one]
    refine ⟨y, Set.ext fun z => ?_⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_permEdges_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h => h.eq_of_right hy, fun h => h ▸ Perm.SameCycle.refl σ z⟩
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_permEdges_iff,
      Finset.mem_coe, Perm.mem_support_cycleOf_iff' hy]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

private lemma card_image_eq_card_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  have h1 : (s.image fun x => (f x, g x)).image Prod.fst = s.image f := by
    rw [Finset.image_image]; rfl
  have h2 : (s.image fun x => (f x, g x)).image Prod.snd = s.image g := by
    rw [Finset.image_image]; rfl
  set P := s.image fun x => (f x, g x)
  have e1 : (P.image Prod.fst).card = P.card := by
    refine Finset.card_image_of_injOn ?_
    rintro _ hp _ hq e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e, (h x hx y hy).1 e⟩
  have e2 : (P.image Prod.snd).card = P.card := by
    refine Finset.card_image_of_injOn ?_
    rintro _ hp _ hq e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨(h x hx y hy).2 e, e⟩
  rw [← h1, ← h2, e1, e2]

lemma mk_eq_iff_cycleOf_eq (σ : Perm V) {x y : V} (hx : x ∈ σ.support) (hy : y ∈ σ.support) :
    (fromEdgeSet (permEdges σ : Set (Sym2 V))).connectedComponentMk x =
        (fromEdgeSet (permEdges σ : Set (Sym2 V))).connectedComponentMk y ↔
      σ.cycleOf x = σ.cycleOf y := by
  rw [ConnectedComponent.eq, reachable_permEdges_iff,
    Perm.sameCycle_iff_cycleOf_eq_of_mem_support hx hy]

lemma cycleFactorsFinset_eq_image_cycleOf (σ : Perm V) :
    σ.cycleFactorsFinset = σ.support.image σ.cycleOf := by
  ext c
  rw [Finset.mem_image]
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
    exact ⟨a, Perm.mem_cycleFactorsFinset_support_le hc ha, (Perm.cycle_is_cycleOf ha hc).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hx

lemma sachsComponents_permEdges (σ : Perm V) :
    sachsComponents (permEdges σ) = Multiset.card σ.cycleType := by
  classical
  set G' := fromEdgeSet (permEdges σ : Set (Sym2 V))
  have hset : {C : G'.ConnectedComponent | 2 ≤ C.supp.ncard} =
      ↑(σ.support.image G'.connectedComponentMk) := by
    ext C
    induction C using ConnectedComponent.ind with
    | h y =>
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      rw [ncard_supp_permEdges]
      constructor
      · intro h2
        split_ifs at h2 with hy
        · omega
        · exact ⟨y, Perm.mem_support.2 hy, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        have hsc : σ.SameCycle x y := (reachable_permEdges_iff σ x y).1 (ConnectedComponent.eq.1 hxy)
        have hy : σ y ≠ y := Perm.mem_support.1 (hsc.mem_support_iff.1 hx)
        rw [ite_eq_right hy]
        exact Perm.two_le_card_support_cycleOf_iff.2 hy
  rw [sachsComponents, hset, Set.ncard_coe_finset, Perm.cycleType_def, Multiset.card_map,
    Finset.card_val, cycleFactorsFinset_eq_image_cycleOf]
  exact card_image_eq_card_image _ _ _ fun x hx y hy => mk_eq_iff_cycleOf_eq σ hx hy

lemma sachsCycles_permEdges (σ : Perm V) :
    sachsCycles (permEdges σ) = (longCycles σ).card := by
  classical
  set G' := fromEdgeSet (permEdges σ : Set (Sym2 V))
  have hset : {C : G'.ConnectedComponent | 3 ≤ C.supp.ncard} =
      ↑((σ.support.filter (fun x => σ (σ x) ≠ x)).image G'.connectedComponentMk) := by
    ext C
    induction C using ConnectedComponent.ind with
    | h y =>
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, Perm.mem_support]
      rw [ncard_supp_permEdges]
      constructor
      · intro h3
        split_ifs at h3 with hy
        · omega
        · exact ⟨y, ⟨hy, (three_le_card_support_cycleOf_iff hy).1 h3⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hl⟩, hxy⟩
        have hsc : σ.SameCycle x y := (reachable_permEdges_iff σ x y).1 (ConnectedComponent.eq.1 hxy)
        have hy : σ y ≠ y := Perm.mem_support.1 (hsc.mem_support_iff.1 (Perm.mem_support.2 hx))
        rw [ite_eq_right hy]
        exact (three_le_card_support_cycleOf_iff hy).2 (sq_apply_ne_of_sameCycle hsc hl)
  rw [sachsCycles, hset, Set.ncard_coe_finset, longCycles]
  exact card_image_eq_card_image _ _ _ fun x hx y hy =>
    mk_eq_iff_cycleOf_eq σ (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1


/-! ### Every Sachs edge set is the edge set of a permutation -/

@[simp] lemma mem_sachsNbrs {S : Finset (Sym2 V)} {v w : V} :
    w ∈ sachsNbrs S v ↔ s(v, w) ∈ S := by
  simp [sachsNbrs]

lemma apply_eq_self_of_forall_not_mem {σ : Perm V} {c : V}
    (h : ∀ d, s(c, d) ∉ permEdges σ) : σ c = c := by
  by_contra hc
  exact h (σ c) (mem_permEdges.2 (Or.inl ⟨rfl, hc⟩))

lemma permEdges_subset_iff {σ : Perm V} {S : Finset (Sym2 V)} :
    permEdges σ ⊆ S ↔ ∀ x, σ x ≠ x → s(x, σ x) ∈ S := by
  simp [permEdges, Finset.image_subset_iff, Perm.mem_support]

omit [Fintype V] in
private lemma eq_or_eq_of_card_eq_two {s : Finset V} (h : s.card = 2) {p q : V} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) {w : V} (hw : w ∈ s) : w = p ∨ w = q := by
  have hs : ({p, q} : Finset V) = s := Finset.eq_of_subset_of_card_le
    (by intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    (by rw [h, Finset.card_pair_eq_two_iff.2 hpq])
  rw [← hs] at hw
  simpa using hw

omit [Fintype V] in
private lemma exists_ne_of_card_eq_two {s : Finset V} (h : s.card = 2) (p : V) : ∃ q ∈ s, q ≠ p := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
  by_cases hx : x = p
  · exact ⟨y, by simp, fun e => hxy (hx.trans e.symm)⟩
  · exact ⟨x, by simp, hx⟩

/-- Remove the path `a - u - b` from `S` and join `a` to `b` directly. -/
private def shortcut (S : Finset (Sym2 V)) (u a b : V) : Finset (Sym2 V) :=
  insert s(a, b) ((S.erase s(u, a)).erase s(u, b))

omit [Fintype V] in
lemma mem_shortcut {S : Finset (Sym2 V)} {u a b : V} {e : Sym2 V} :
    e ∈ shortcut S u a b ↔ e = s(a, b) ∨ (e ≠ s(u, b) ∧ e ≠ s(u, a) ∧ e ∈ S) := by
  simp [shortcut, Finset.mem_insert, Finset.mem_erase]

omit [Fintype V] in
lemma shortcut_comm (S : Finset (Sym2 V)) (u a b : V) : shortcut S u a b = shortcut S u b a := by
  rw [shortcut, shortcut, Sym2.eq_swap, Finset.erase_right_comm]

omit [Fintype V] in
lemma mem_shortcut_left {S : Finset (Sym2 V)} {u a b w : V} (hab : a ≠ b) (hau : a ≠ u) :
    s(a, w) ∈ shortcut S u a b ↔ w = b ∨ (w ≠ u ∧ s(a, w) ∈ S) := by
  rw [mem_shortcut]
  simp [hab, hau]

private lemma shortcut_back {S : Finset (Sym2 V)} {u a b : V} {σ' : Perm V}
    (hσ' : permEdges σ' = shortcut S u a b) (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (ha2 : (sachsNbrs S a).card = 2) (hb2 : (sachsNbrs S b).card = 2)
    (huNb : u ∈ sachsNbrs S b) (hσa : σ' a = b) : σ' b = a ↔ s(a, b) ∈ S := by
  constructor
  · intro hσb
    by_contra hT
    obtain ⟨a', ha'N, ha'u⟩ := exists_ne_of_card_eq_two ha2 u
    have ha'b : a' ≠ b := fun h => hT (h ▸ mem_sachsNbrs.1 ha'N)
    have hm : s(a, a') ∈ permEdges σ' := by
      rw [hσ', mem_shortcut_left hab hau]
      exact Or.inr ⟨ha'u, mem_sachsNbrs.1 ha'N⟩
    rcases mem_permEdges.1 hm with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha'b (h1.symm.trans hσa)
    · exact ha'b (σ'.injective (h1.trans hσb.symm))
  · intro hT
    have hbaE : s(b, a) ∈ permEdges σ' := by
      rw [hσ', Sym2.eq_swap]; exact mem_shortcut.2 (Or.inl rfl)
    have hb' := ne_of_mem_permEdges hbaE
    have hm : s(b, σ' b) ∈ shortcut S u a b := hσ' ▸ mem_permEdges.2 (Or.inl ⟨rfl, hb'⟩)
    rw [shortcut_comm, mem_shortcut_left hab.symm hbu] at hm
    rcases hm with h | ⟨hne, hS⟩
    · exact h
    · rcases eq_or_eq_of_card_eq_two hb2 huNb
        (mem_sachsNbrs.2 (by rw [Sym2.eq_swap]; exact hT)) (Ne.symm hau)
        (mem_sachsNbrs.2 hS) with h | h
      · exact absurd h hne
      · exact h

private lemma shortcut_step {S : Finset (Sym2 V)} {u a b : V} {σ' : Perm V}
    (hσ' : permEdges σ' = shortcut S u a b) (hu : σ' u = u) (hσa : σ' a = b)
    (hba : σ' b = a ↔ s(a, b) ∈ S) (hua : s(u, a) ∈ S) (hub : s(u, b) ∈ S)
    (hau : a ≠ u) (hbu : b ≠ u) (hab : a ≠ b) : permEdges (swap u b * σ') = S := by
  set σ := swap u b * σ' with hσdef
  have hσa' : σ a = u := by rw [hσdef, Perm.mul_apply, hσa, swap_apply_right]
  have hσu' : σ u = b := by rw [hσdef, Perm.mul_apply, hu, swap_apply_left]
  have hσx : ∀ x, x ≠ a → x ≠ u → σ x = σ' x := by
    intro x hxa hxu
    rw [hσdef, Perm.mul_apply, swap_apply_of_ne_of_ne
      (fun e => hxu (σ'.injective (e.trans hu.symm)))
      (fun e => hxa (σ'.injective (e.trans hσa.symm)))]
  apply subset_antisymm
  · rw [permEdges_subset_iff]
    intro x hx
    by_cases hxa : x = a
    · rw [hxa, hσa', Sym2.eq_swap]; exact hua
    by_cases hxu : x = u
    · rw [hxu, hσu']; exact hub
    rw [hσx x hxa hxu] at hx ⊢
    have hm : s(x, σ' x) ∈ shortcut S u a b := hσ' ▸ mem_permEdges.2 (Or.inl ⟨rfl, hx⟩)
    rcases mem_shortcut.1 hm with h | ⟨-, -, h⟩
    · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact absurd h1 hxa
      · rw [h]; rw [h1] at h2; exact hba.1 h2
    · exact h
  · intro e he
    revert he
    refine Sym2.ind (fun p q => ?_) e
    intro hpq
    have key : ∀ x y, σ' x = y → σ' x ≠ x → s(x, y) ∈ S → s(x, y) ∈ permEdges σ := by
      intro x y hxy hx hS
      have hxu : x ≠ u := fun h => hx (by rw [h, hu])
      by_cases hxa : x = a
      · have hy : y = b := by rw [← hxy, hxa, hσa]
        rw [hxa, hy] at hS ⊢
        have hσb : σ b = a := by rw [hσx b hab.symm hbu]; exact hba.2 hS
        rw [Sym2.eq_swap]
        exact mem_permEdges.2 (Or.inl ⟨hσb, by rw [hσb]; exact hab⟩)
      · exact mem_permEdges.2 (Or.inl ⟨by rw [hσx x hxa hxu, hxy], by rw [hσx x hxa hxu]; exact hx⟩)
    by_cases h1 : s(p, q) = s(u, a)
    · rw [h1, Sym2.eq_swap]
      exact mem_permEdges.2 (Or.inl ⟨hσa', by rw [hσa']; exact hau.symm⟩)
    by_cases h2 : s(p, q) = s(u, b)
    · rw [h2]
      exact mem_permEdges.2 (Or.inl ⟨hσu', by rw [hσu']; exact hbu⟩)
    have hm : s(p, q) ∈ permEdges σ' := by rw [hσ']; exact mem_shortcut.2 (Or.inr ⟨h2, h1, hpq⟩)
    rcases mem_permEdges.1 hm with ⟨h, hne⟩ | ⟨h, hne⟩
    · exact key p q h hne hpq
    · rw [Sym2.eq_swap]; exact key q p h hne (by rw [Sym2.eq_swap]; exact hpq)

private lemma card_sachsNbrs_shortcut {S T : Finset (Sym2 V)} {u a b : V}
    (hT : ∀ w, s(a, w) ∈ T ↔ w = b ∨ (w ≠ u ∧ s(a, w) ∈ S)) (huN : u ∈ sachsNbrs S a)
    (h2 : (sachsNbrs S a).card = 2) (hbu : b ≠ u) :
    (sachsNbrs T a).card = if b ∈ sachsNbrs S a then 1 else 2 := by
  have hN : sachsNbrs T a = insert b ((sachsNbrs S a).erase u) := by
    ext w
    rw [mem_sachsNbrs, hT, Finset.mem_insert, Finset.mem_erase, mem_sachsNbrs]
  have he : ((sachsNbrs S a).erase u).card = 1 := by rw [Finset.card_erase_of_mem huN, h2]
  rw [hN]
  split_ifs with hb
  · rw [Finset.card_insert_of_mem (Finset.mem_erase.2 ⟨hbu, hb⟩), he]
  · rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)), he]

theorem exists_perm_permEdges_eq_aux (n : ℕ) : ∀ S : Finset (Sym2 V), S.card = n →
    (∀ e ∈ S, ¬ e.IsDiag) → (∀ v, (sachsNbrs S v).card ≤ 2) →
    (∀ v w, s(v, w) ∈ S → (sachsNbrs S v).card = (sachsNbrs S w).card) →
    ∃ σ : Perm V, permEdges σ = S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hdiag hdeg heq
  rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · exact ⟨1, by simp [permEdges]⟩
  revert he
  refine Sym2.ind (fun u v => ?_) e
  intro he
  have huv : u ≠ v := fun h => hdiag _ he (Sym2.mk_isDiag_iff.2 h)
  have hvN : v ∈ sachsNbrs S u := mem_sachsNbrs.2 he
  have hd1 : 1 ≤ (sachsNbrs S u).card := Finset.card_pos.2 ⟨v, hvN⟩
  have hn1 : 1 ≤ n := hn ▸ Finset.card_pos.2 ⟨_, he⟩
  rcases (by have := hdeg u; omega :
      (sachsNbrs S u).card = 1 ∨ (sachsNbrs S u).card = 2) with h1 | h2
  · -- `u v` is an isolated edge (a `K₂` component)
    have hone : ∀ {c d : V}, (sachsNbrs S c).card = 1 → s(c, d) ∈ S → ∀ w, s(c, w) ∈ S → w = d := by
      intro c d hc hd w hw
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
      have h1' := mem_sachsNbrs.2 hw
      have h2' := mem_sachsNbrs.2 hd
      rw [ha, Finset.mem_singleton] at h1' h2'
      rw [h1', h2']
    have hNu : ∀ w, s(u, w) ∈ S → w = v := hone h1 he
    have hNv : ∀ w, s(v, w) ∈ S → w = u :=
      hone ((heq u v he) ▸ h1) (by rw [Sym2.eq_swap]; exact he)
    set S' := S.erase s(u, v) with hS'def
    have hcard : S'.card < n := by rw [Finset.card_erase_of_mem he]; omega
    have hS'u : ∀ w, s(u, w) ∉ S' := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact hw.1 (by rw [hNu w hw.2])
    have hS'v : ∀ w, s(v, w) ∉ S' := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact hw.1 (by rw [hNv w hw.2, Sym2.eq_swap])
    have hN' : ∀ c, c ≠ u → c ≠ v → sachsNbrs S' c = sachsNbrs S c := by
      intro c hcu hcv
      ext w
      simp only [mem_sachsNbrs, hS'def, Finset.mem_erase, ne_eq, and_iff_right_iff_imp]
      intro _ hcw
      rcases Sym2.eq_iff.1 hcw with ⟨h, _⟩ | ⟨h, _⟩
      · exact hcu h
      · exact hcv h
    have hend : ∀ {p q : V}, s(p, q) ∈ S' → p ≠ u ∧ p ≠ v := fun {p q} hpq =>
      ⟨fun h => hS'u q (by rw [← h]; exact hpq), fun h => hS'v q (by rw [← h]; exact hpq)⟩
    obtain ⟨σ', hσ'⟩ := ih S'.card hcard S' rfl
      (fun e he => hdiag e (Finset.mem_of_mem_erase he))
      (fun c => (Finset.card_le_card (fun w hw => by
        rw [mem_sachsNbrs] at hw ⊢; exact Finset.mem_of_mem_erase hw)).trans (hdeg c))
      (by
        intro a b hab
        have ha := hend hab
        have hb := hend (show s(b, a) ∈ S' by rw [Sym2.eq_swap]; exact hab)
        rw [hN' a ha.1 ha.2, hN' b hb.1 hb.2]
        exact heq a b (Finset.mem_of_mem_erase hab))
    have hu' : σ' u = u := apply_eq_self_of_forall_not_mem (by rw [hσ']; exact hS'u)
    have hv' : σ' v = v := apply_eq_self_of_forall_not_mem (by rw [hσ']; exact hS'v)
    refine ⟨swap u v * σ', ?_⟩
    have hτu : (swap u v * σ') u = v := by rw [Perm.mul_apply, hu', swap_apply_left]
    have hτv : (swap u v * σ') v = u := by rw [Perm.mul_apply, hv', swap_apply_right]
    have hτx : ∀ x, x ≠ u → x ≠ v → (swap u v * σ') x = σ' x := fun x hxu hxv => by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne
        (fun e => hxu (σ'.injective (e.trans hu'.symm)))
        (fun e => hxv (σ'.injective (e.trans hv'.symm)))]
    apply subset_antisymm
    · rw [permEdges_subset_iff]
      intro x hx
      by_cases hxu : x = u
      · rw [hxu, hτu]; exact he
      by_cases hxv : x = v
      · rw [hxv, hτv, Sym2.eq_swap]; exact he
      rw [hτx x hxu hxv] at hx ⊢
      have : s(x, σ' x) ∈ S' := hσ' ▸ mem_permEdges.2 (Or.inl ⟨rfl, hx⟩)
      exact Finset.mem_of_mem_erase this
    · intro e he'
      revert he'
      refine Sym2.ind (fun p q => ?_) e
      intro hpq
      by_cases hpe : s(p, q) = s(u, v)
      · rw [hpe]; exact mem_permEdges.2 (Or.inl ⟨hτu, by rw [hτu]; exact huv.symm⟩)
      have hm' : s(p, q) ∈ S' := Finset.mem_erase.2 ⟨hpe, hpq⟩
      have hm : s(p, q) ∈ permEdges σ' := by rw [hσ']; exact hm'
      have hp := hend hm'
      have hq := hend (show s(q, p) ∈ S' by rw [Sym2.eq_swap]; exact hm')
      rcases mem_permEdges.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_permEdges.2 (Or.inl ⟨by rw [hτx p hp.1 hp.2, h1],
          by rw [hτx p hp.1 hp.2]; exact h2⟩)
      · exact mem_permEdges.2 (Or.inr ⟨by rw [hτx q hq.1 hq.2, h1],
          by rw [hτx q hq.1 hq.2]; exact h2⟩)
  · -- `u` has two neighbours `a, b`: shortcut `a - u - b` to `a - b`
    obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.1 h2
    have hua : s(u, a) ∈ S := mem_sachsNbrs.1 (by rw [hNab]; simp)
    have hub : s(u, b) ∈ S := mem_sachsNbrs.1 (by rw [hNab]; simp)
    have hNu : ∀ w, s(u, w) ∈ S → w = a ∨ w = b := fun w hw => by
      have := mem_sachsNbrs.2 hw
      rw [hNab] at this
      simpa using this
    have hau : a ≠ u := fun h => hdiag _ hua (Sym2.mk_isDiag_iff.2 h.symm)
    have hbu : b ≠ u := fun h => hdiag _ hub (Sym2.mk_isDiag_iff.2 h.symm)
    have ha2 : (sachsNbrs S a).card = 2 := by rw [← heq u a hua]; exact h2
    have hb2 : (sachsNbrs S b).card = 2 := by rw [← heq u b hub]; exact h2
    have huNa : u ∈ sachsNbrs S a := mem_sachsNbrs.2 (by rw [Sym2.eq_swap]; exact hua)
    have huNb : u ∈ sachsNbrs S b := mem_sachsNbrs.2 (by rw [Sym2.eq_swap]; exact hub)
    set S' := shortcut S u a b with hS'def
    have hcard : S'.card < n := by
      have hm : s(u, b) ∈ S.erase s(u, a) :=
        Finset.mem_erase.2 ⟨by simp [Ne.symm hab, hau.symm], hub⟩
      have hpos := Finset.card_pos.2 ⟨_, hm⟩
      rw [Finset.card_erase_of_mem hua] at hpos
      calc S'.card ≤ ((S.erase s(u, a)).erase s(u, b)).card + 1 := Finset.card_insert_le _ _
        _ = n - 1 - 1 + 1 := by rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hua, hn]
        _ < n := by omega
    have hS'u : ∀ w, s(u, w) ∉ S' := by
      intro w hw
      rcases mem_shortcut.1 hw with h | ⟨h1, h2, h3⟩
      · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hau h.symm
        · exact hbu h.symm
      · rcases hNu w h3 with rfl | rfl
        · exact h2 rfl
        · exact h1 rfl
    have hNother : ∀ c, c ≠ u → c ≠ a → c ≠ b → sachsNbrs S' c = sachsNbrs S c := by
      intro c hcu hca hcb
      ext w
      rw [mem_sachsNbrs, mem_sachsNbrs, mem_shortcut]
      simp [hcu, hca, hcb]
    have hNa : ∀ w, s(a, w) ∈ S' ↔ w = b ∨ (w ≠ u ∧ s(a, w) ∈ S) :=
      fun w => mem_shortcut_left hab hau
    have hNb : ∀ w, s(b, w) ∈ S' ↔ w = a ∨ (w ≠ u ∧ s(b, w) ∈ S) := by
      intro w; rw [hS'def, shortcut_comm]; exact mem_shortcut_left hab.symm hbu
    have hTba : s(b, a) ∈ S ↔ s(a, b) ∈ S := by rw [Sym2.eq_swap]
    have hcardA : (sachsNbrs S' a).card = if s(a, b) ∈ S then 1 else 2 := by
      rw [card_sachsNbrs_shortcut hNa huNa ha2 hbu]; simp only [mem_sachsNbrs]
    have hcardB : (sachsNbrs S' b).card = if s(a, b) ∈ S then 1 else 2 := by
      rw [card_sachsNbrs_shortcut hNb huNb hb2 hau]; simp only [mem_sachsNbrs, hTba]
    have hdegS' : ∀ c, c ≠ u → (sachsNbrs S' c).card =
        if (c = a ∨ c = b) ∧ s(a, b) ∈ S then 1 else (sachsNbrs S c).card := by
      intro c hcu
      by_cases hca : c = a
      · rw [hca, hcardA, ha2]; by_cases hT : s(a, b) ∈ S <;> simp [hT]
      by_cases hcb : c = b
      · rw [hcb, hcardB, hb2]; by_cases hT : s(a, b) ∈ S <;> simp [hT]
      rw [hNother c hcu hca hcb]; simp [hca, hcb]
    have hNu' : sachsNbrs S' u = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun w hw => hS'u w (mem_sachsNbrs.1 hw))
    obtain ⟨σ', hσ'⟩ := ih S'.card hcard S' rfl
      (by
        intro e he'
        rcases mem_shortcut.1 he' with h | ⟨-, -, h⟩
        · rw [h, Sym2.mk_isDiag_iff]; exact hab
        · exact hdiag e h)
      (by
        intro c
        by_cases hcu : c = u
        · rw [hcu, hNu']; simp
        rw [hdegS' c hcu]
        split_ifs
        · omega
        · exact hdeg c)
      (by
        intro x y hxy
        have hx : x ≠ u := fun h => hS'u y (by rw [← h]; exact hxy)
        have hy : y ≠ u := fun h => hS'u x (by rw [← h, Sym2.eq_swap]; exact hxy)
        rw [hdegS' x hx, hdegS' y hy]
        rcases mem_shortcut.1 hxy with h | ⟨-, -, hS⟩
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha2, hb2]
        · have hE := heq x y hS
          by_cases hT : s(a, b) ∈ S
          · have hNSa : ∀ w, s(a, w) ∈ S → w = u ∨ w = b := fun w hw =>
              eq_or_eq_of_card_eq_two ha2 huNa (mem_sachsNbrs.2 hT) hbu.symm (mem_sachsNbrs.2 hw)
            have hNSb : ∀ w, s(b, w) ∈ S → w = u ∨ w = a := fun w hw =>
              eq_or_eq_of_card_eq_two hb2 huNb (mem_sachsNbrs.2 (hTba.2 hT)) hau.symm
                (mem_sachsNbrs.2 hw)
            have hS' : s(y, x) ∈ S := by rw [Sym2.eq_swap]; exact hS
            have hiff : (x = a ∨ x = b) ↔ (y = a ∨ y = b) := by
              constructor
              · rintro (rfl | rfl)
                · rcases hNSa y hS with h | h
                  · exact absurd h hy
                  · exact Or.inr h
                · rcases hNSb y hS with h | h
                  · exact absurd h hy
                  · exact Or.inl h
              · rintro (rfl | rfl)
                · rcases hNSa x hS' with h | h
                  · exact absurd h hx
                  · exact Or.inr h
                · rcases hNSb x hS' with h | h
                  · exact absurd h hx
                  · exact Or.inl h
            simp only [hT, and_true, hiff, hE]
          · simp [hT, hE])
    have hu' : σ' u = u := apply_eq_self_of_forall_not_mem (by rw [hσ']; exact hS'u)
    have habE : s(a, b) ∈ permEdges σ' := by rw [hσ']; exact mem_shortcut.2 (Or.inl rfl)
    by_cases hσa : σ' a = b
    · exact ⟨_, shortcut_step hσ' hu' hσa
        (shortcut_back hσ' hab hau hbu ha2 hb2 huNb hσa) hua hub hau hbu hab⟩
    · have hσb : σ' b = a := by
        rcases mem_permEdges.1 habE with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hσa
        · exact h
      have hσ'' : permEdges σ' = shortcut S u b a := hσ'.trans (shortcut_comm S u a b)
      exact ⟨_, shortcut_step hσ'' hu' hσb
        (shortcut_back hσ'' hab.symm hbu hau hb2 ha2 huNa hσb) hub hua hbu hau hab.symm⟩


/-! ### Sachs subgraphs and Sachs' theorem -/

lemma mem_sachsSubgraphs {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    S ∈ sachsSubgraphs G ↔ IsSachsSubgraph G S := by
  classical
  simp [sachsSubgraphs]

lemma card_sachsNbrs_permEdges (σ : Perm V) (v : V) :
    (sachsNbrs (permEdges σ) v).card =
      if σ v = v then 0 else if σ (σ v) = v then 1 else 2 := by
  split_ifs with h1 h2
  · rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    rw [mem_sachsNbrs] at hw
    exact ne_of_mem_permEdges hw h1
  · rw [Finset.card_eq_one]
    refine ⟨σ v, Finset.ext fun w => ?_⟩
    rw [mem_sachsNbrs, mem_permEdges, Finset.mem_singleton]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact h.symm
      · rw [← h]; apply σ.injective; rw [h, h2]
    · rintro rfl
      exact Or.inl ⟨rfl, h1⟩
  · have hne : σ v ≠ σ⁻¹ v := by
      intro e
      apply h2
      rw [e, perm_apply_inv]
    rw [Finset.card_eq_two]
    refine ⟨σ v, σ⁻¹ v, hne, Finset.ext fun w => ?_⟩
    rw [mem_sachsNbrs, mem_permEdges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← h, perm_inv_apply])
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, h1⟩
      · refine Or.inr ⟨perm_apply_inv _ _, ?_⟩
        rw [perm_apply_inv]
        intro e
        apply h1
        have := congrArg σ e
        rw [perm_apply_inv] at this
        exact this

lemma isSachsSubgraph_permEdges {G : SimpleGraph V} {σ : Perm V}
    (hσ : ∀ i, σ i ≠ i → G.Adj (σ i) i) : IsSachsSubgraph G (permEdges σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact (G.mem_edgeSet).2 (hσ i (Perm.mem_support.1 hi)).symm
  · intro v
    rw [card_sachsNbrs_permEdges]
    split_ifs <;> omega
  · intro v w h
    have key : ∀ x, (sachsNbrs (permEdges σ) (σ x)).card = (sachsNbrs (permEdges σ) x).card := by
      intro x
      rw [card_sachsNbrs_permEdges, card_sachsNbrs_permEdges]
      simp only [σ.injective.eq_iff]
    rcases mem_permEdges.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (key v).symm
    · exact key w

lemma isEdgePerm_of_permEdges_subset {G : SimpleGraph V} {σ : Perm V}
    (h : (permEdges σ : Set (Sym2 V)) ⊆ G.edgeSet) : ∀ i, σ i ≠ i → G.Adj (σ i) i := by
  intro i hi
  have := h (Finset.mem_coe.2 (mem_permEdges.2 (Or.inl ⟨rfl, hi⟩)))
  exact ((G.mem_edgeSet).1 this).symm

/-- **Sachs' theorem** (1964). The characteristic polynomial `det(x I - A)` of the adjacency
matrix of a finite simple graph `G` on `n` vertices is the sum, over all Sachs subgraphs `S`
(spanning subgraphs of a vertex subset whose components are single edges or cycles), of
`(-1)^{c(S)} 2^{r(S)} x^{n - |V(S)|}`, where `c(S)` is the number of components and `r(S)` the
number of cycles of `S`. -/
theorem sachs_charpoly {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).charpoly = ∑ S ∈ sachsSubgraphs G,
      C ((-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S) *
        X ^ (Fintype.card V - (sachsVertices S).card) := by
  classical
  rw [charpoly_adjMatrix_eq_sum_perm, ← Finset.sum_fiberwise_of_maps_to
    (g := permEdges) (t := sachsSubgraphs G)
    (fun σ hσ => mem_sachsSubgraphs.2 (isSachsSubgraph_permEdges (Finset.mem_filter.1 hσ).2))]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hsub, hdeg, heq⟩ := mem_sachsSubgraphs.1 hS
  obtain ⟨σ₀, rfl⟩ := exists_perm_permEdges_eq_aux _ S rfl
    (fun e he => G.not_isDiag_of_mem_edgeSet (hsub (Finset.mem_coe.2 he))) hdeg heq
  have hfilter : (univ.filter (fun σ : Perm V => ∀ i, σ i ≠ i → G.Adj (σ i) i)).filter
      (fun σ => permEdges σ = permEdges σ₀) =
      univ.filter (fun σ : Perm V => permEdges σ = permEdges σ₀) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact isEdgePerm_of_permEdges_subset (h ▸ hsub)
  rw [hfilter]
  have hterm : ∀ σ ∈ univ.filter (fun σ : Perm V => permEdges σ = permEdges σ₀),
      C ((-1 : R) ^ Multiset.card σ.cycleType) * X ^ (Fintype.card V - σ.support.card) =
      C ((-1 : R) ^ sachsComponents (permEdges σ₀)) *
        X ^ (Fintype.card V - (sachsVertices (permEdges σ₀)).card) := by
    intro σ hσ
    rw [(Finset.mem_filter.1 hσ).2.symm, sachsComponents_permEdges, sachsVertices_permEdges]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_permEdges_eq,
    sachsCycles_permEdges, nsmul_eq_mul]
  simp only [map_mul, map_pow, map_neg, map_one, Nat.cast_pow, Nat.cast_ofNat, map_ofNat]
  ring

/-- **Sachs' coefficient formula.** For `k ≤ n`, the coefficient `a_k` of `x^{n-k}` in the
characteristic polynomial is the sum of `(-1)^{c(S)} 2^{r(S)}` over the Sachs subgraphs `S` with
`k` vertices. -/
theorem sachs_coeff {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - k) =
      ∑ S ∈ (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = k),
        (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S := by
  rw [sachs_charpoly, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  have hle : (sachsVertices S).card ≤ Fintype.card V := Finset.card_le_univ _
  have hiff : Fintype.card V - k = Fintype.card V - (sachsVertices S).card ↔
      (sachsVertices S).card = k := by omega
  simp only [hiff]


/-! ### The first coefficients -/

lemma exists_perm_of_mem_sachsSubgraphs {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : S ∈ sachsSubgraphs G) : ∃ σ : Perm V, permEdges σ = S := by
  obtain ⟨hsub, hdeg, heq⟩ := mem_sachsSubgraphs.1 hS
  exact exists_perm_permEdges_eq_aux _ S rfl
    (fun e he => G.not_isDiag_of_mem_edgeSet (hsub (Finset.mem_coe.2 he))) hdeg heq

lemma permEdges_swap {u v : V} (h : u ≠ v) : permEdges (swap u v) = {s(u, v)} := by
  simp [permEdges, Perm.support_swap h, swap_apply_left, swap_apply_right, Sym2.eq_swap]

/-- `a₁ = 0`: the coefficient of `x^{n-1}` vanishes (no Sachs subgraph has one vertex). -/
theorem sachs_coeff_one {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 1) = 0 := by
  rw [sachs_coeff G hn]
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨hS, h1⟩ := Finset.mem_filter.1 hS
  obtain ⟨σ, rfl⟩ := exists_perm_of_mem_sachsSubgraphs hS
  rw [sachsVertices_permEdges] at h1
  exact absurd h1 (Perm.card_support_ne_one σ)

/-- `a₂ = -|E|`: the coefficient of `x^{n-2}` is minus the number of edges (the Sachs subgraphs
with two vertices are the single edges, each with `c = 1`, `r = 0`). -/
theorem sachs_coeff_two {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 2) = -(G.edgeFinset.card : R) := by
  classical
  rw [sachs_coeff G hn]
  have hterm : ∀ S ∈ (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = 2),
      (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S = -1 := by
    intro S hS
    obtain ⟨hS, h2⟩ := Finset.mem_filter.1 hS
    obtain ⟨σ, rfl⟩ := exists_perm_of_mem_sachsSubgraphs hS
    rw [sachsVertices_permEdges] at h2
    have hsw := Perm.card_support_eq_two.1 h2
    rw [sachsComponents_permEdges, sachsCycles_permEdges,
      Perm.card_cycleType_eq_one.2 hsw.isCycle]
    obtain ⟨u, v, huv, rfl⟩ := hsw
    have hl : longCycles (swap u v) = ∅ := by
      simp [longCycles, swap_apply_self]
    rw [hl]
    simp
  have himage : (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = 2) =
      G.edgeFinset.image (fun e => {e}) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hS, h2⟩
      obtain ⟨σ, rfl⟩ := exists_perm_of_mem_sachsSubgraphs hS
      rw [sachsVertices_permEdges] at h2
      obtain ⟨u, v, huv, rfl⟩ := Perm.card_support_eq_two.1 h2
      rw [permEdges_swap huv] at hS ⊢
      refine ⟨s(u, v), ?_, rfl⟩
      rw [mem_edgeFinset]
      exact (mem_sachsSubgraphs.1 hS).1 (by simp)
    · rintro ⟨e, he, rfl⟩
      revert he
      refine Sym2.ind (fun u v => ?_) e
      intro he
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [← permEdges_swap he.ne]
      refine ⟨mem_sachsSubgraphs.2 (isSachsSubgraph_permEdges fun i hi => ?_), ?_⟩
      · rcases (swap_apply_ne_self_iff.1 hi).2 with rfl | rfl
        · rw [swap_apply_left]; exact he.symm
        · rw [swap_apply_right]; exact he
      · rw [sachsVertices_permEdges, Perm.support_swap he.ne, Finset.card_pair he.ne]
  rw [Finset.sum_congr rfl hterm, himage, Finset.sum_const,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  simp


private lemma isThreeCycle_apply_eq_or {σ : Perm V} (h3 : σ.IsThreeCycle) {p q : V}
    (hp : p ∈ σ.support) (hq : q ∈ σ.support) (hpq : p ≠ q) : σ p = q ∨ σ q = p := by
  rw [(h3.support_eq_iff_mem_support).2 hp] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact Or.inl rfl
  · right
    have h := congrArg (fun f : Perm V => f p) (pow_orderOf_eq_one σ)
    rw [h3.orderOf] at h
    simpa [pow_succ, Perm.mul_apply] using h

lemma mem_permEdges_of_isThreeCycle {σ : Perm V} (h3 : σ.IsThreeCycle) {p q : V} :
    s(p, q) ∈ permEdges σ ↔ p ∈ σ.support ∧ q ∈ σ.support ∧ p ≠ q := by
  constructor
  · intro h
    rcases mem_permEdges.1 h with ⟨rfl, hp⟩ | ⟨rfl, hq⟩
    · exact ⟨Perm.mem_support.2 hp, Perm.apply_mem_support.2 (Perm.mem_support.2 hp),
        fun e => hp e.symm⟩
    · exact ⟨Perm.apply_mem_support.2 (Perm.mem_support.2 hq), Perm.mem_support.2 hq, hq⟩
  · rintro ⟨hp, hq, hpq⟩
    rcases isThreeCycle_apply_eq_or h3 hp hq hpq with h | h
    · exact mem_permEdges.2 (Or.inl ⟨h, by rw [h]; exact fun e => hpq e.symm⟩)
    · exact mem_permEdges.2 (Or.inr ⟨h, by rw [h]; exact hpq⟩)

/-- `a₃ = -2 · (number of triangles)`: the Sachs subgraphs with three vertices are the
triangles, each with `c = 1`, `r = 1`. Triangles are the 3-cliques `G.cliqueFinset 3`. -/
theorem sachs_coeff_three {R : Type*} [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 3) =
      -2 * ((G.cliqueFinset 3).card : R) := by
  classical
  rw [sachs_coeff G hn]
  set F := (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = 3) with hFdef
  have hthree : ∀ S ∈ F, ∃ σ : Perm V, permEdges σ = S ∧ σ.IsThreeCycle := by
    intro S hS
    obtain ⟨hS, h3⟩ := Finset.mem_filter.1 hS
    obtain ⟨σ, rfl⟩ := exists_perm_of_mem_sachsSubgraphs hS
    rw [sachsVertices_permEdges] at h3
    exact ⟨σ, rfl, card_support_eq_three_iff.1 h3⟩
  have hterm : ∀ S ∈ F, (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S = -2 := by
    intro S hS
    obtain ⟨σ, rfl, h3⟩ := hthree S hS
    rw [sachsComponents_permEdges, sachsCycles_permEdges,
      Perm.card_cycleType_eq_one.2 h3.isCycle]
    have hl : longCycles σ = {σ} := by
      have hsupp : ∀ x ∈ σ.support, σ.cycleOf x = σ := fun x hx =>
        h3.isCycle.cycleOf_eq (Perm.mem_support.1 hx)
      have hlong : ∀ x ∈ σ.support, σ (σ x) ≠ x := by
        intro x hx
        rw [← three_le_card_support_cycleOf_iff (Perm.mem_support.1 hx), hsupp x hx,
          h3.card_support]
      have hfilt : σ.support.filter (fun x => σ (σ x) ≠ x) = σ.support :=
        Finset.filter_true_of_mem hlong
      obtain ⟨x, hx⟩ := h3.isCycle.nonempty_support
      ext c
      rw [longCycles, hfilt, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hsupp y hy
      · rintro rfl; exact ⟨x, hx, hsupp x hx⟩
    rw [hl, Finset.card_singleton]
    ring
  have hinj : Set.InjOn sachsVertices (F : Set (Finset (Sym2 V))) := by
    intro S₁ h₁ S₂ h₂ hV
    obtain ⟨σ₁, rfl, h3₁⟩ := hthree S₁ h₁
    obtain ⟨σ₂, rfl, h3₂⟩ := hthree S₂ h₂
    rw [sachsVertices_permEdges, sachsVertices_permEdges] at hV
    ext e
    refine Sym2.ind (fun p q => ?_) e
    rw [mem_permEdges_of_isThreeCycle h3₁, mem_permEdges_of_isThreeCycle h3₂, hV]
  have himage : F.image sachsVertices = G.cliqueFinset 3 := by
    ext t
    rw [Finset.mem_image, mem_cliqueFinset_iff]
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨σ, rfl, h3⟩ := hthree S hS
      have hsub := (mem_sachsSubgraphs.1 (Finset.mem_filter.1 hS).1).1
      rw [sachsVertices_permEdges, isNClique_iff, isClique_iff]
      refine ⟨fun p hp q hq hpq => ?_, h3.card_support⟩
      have hm : s(p, q) ∈ permEdges σ := (mem_permEdges_of_isThreeCycle h3).2 ⟨hp, hq, hpq⟩
      exact (G.mem_edgeSet).1 (hsub (Finset.mem_coe.2 hm))
    · intro ht
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 ht
      have hnd : [a, b, c].Nodup := by simp [hab.ne, hac.ne, hbc.ne]
      have hsupp := Perm.support_swap_mul_swap hnd
      have hadj : ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V), x ≠ y →
          G.Adj x y := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | assumption | exact Adj.symm ‹_›
      refine ⟨permEdges (swap a b * swap b c), Finset.mem_filter.2 ⟨mem_sachsSubgraphs.2
        (isSachsSubgraph_permEdges fun i hi => ?_), ?_⟩, ?_⟩
      · have hi' : i ∈ (swap a b * swap b c).support := Perm.mem_support.2 hi
        have hσi : (swap a b * swap b c) i ∈ (swap a b * swap b c).support :=
          Perm.apply_mem_support.2 hi'
        rw [hsupp] at hi' hσi
        exact hadj _ hσi _ hi' hi
      · rw [sachsVertices_permEdges, hsupp, Finset.card_eq_three]
        exact ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
      · rw [sachsVertices_permEdges, hsupp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Finset.card_image_of_injOn hinj, himage,
    nsmul_eq_mul]
  ring

end Coelestis.ChemicalGraph
