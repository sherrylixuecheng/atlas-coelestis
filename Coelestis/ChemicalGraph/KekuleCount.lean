import Coelestis.ChemicalGraph.Sachs
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Kekulé structure count from the adjacency determinant (CG-06)

Dewar and Longuet-Higgins (1952) connected resonance theory (counting Kekulé structures) with
Hückel molecular-orbital theory (the adjacency matrix of the carbon skeleton). For an even
alternant hydrocarbon whose rings all have `4m + 2` atoms (benzenoid hydrocarbons such as
benzene, naphthalene, anthracene) the determinant of the adjacency matrix `A` — the product of the
Hückel eigenvalues `λ` (energies `α + λ β`), i.e. the constant term of the secular polynomial — is
`det A = (-1)^{n/2} K²`, where `K` is the number of Kekulé structures. In particular such a molecule
has a non-bonding level (`λ = 0`) exactly when it has no Kekulé structure.

Setting. `G` is a finite simple graph (the hydrogen-suppressed carbon skeleton; no loops, multiple
bonds, weights or heteroatom parameters) on a vertex type `V` with `n = Fintype.card V` vertices;
`A = G.adjMatrix ℤ` (over any commutative ring for CG-06.1 and CG-06.2).

Definitions.
* A *Kekulé structure* is a perfect matching of `G` (a choice of double bonds covering every
  atom exactly once): Mathlib's `G.Subgraph` with `IsPerfectMatching`. `kekuleCount G = K(G)` is the
  number of them (`Set.ncard`).
* *Alternant* is Mathlib's `G.IsBipartite` (`G.Colorable 2`: the atoms can be starred and unstarred
  so that bonds join starred to unstarred atoms).
* The *ring condition* is `∀ v (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length`: no cycle (ring) of `G`
  has a number of atoms divisible by four. For an alternant graph all cycles are even, so this says
  every ring has `4m + 2` atoms (no 4-, 8-, 12-membered … rings). It concerns every cycle of the
  graph, not only the faces of a planar drawing: in naphthalene the 10-atom perimeter is also a
  cycle (10 ≡ 2 mod 4).
* An *edge permutation* is a permutation `σ` of the atoms with `σ i` bonded to `i` for every `i`
  (the permutations with non-zero Leibniz term in `det A`; they are the full-support permutations of
  CG-05.1).

Results.
* CG-06.1 `det_adjMatrix_eq_sum_sachs`: Sachs form of the determinant,
  `det A = (-1)^n Σ_{S spanning Sachs subgraph} (-1)^{c(S)} 2^{r(S)}` (CG-05.3 at `k = n`).
* CG-06.2 `det_adjMatrix_eq_sum_sign`: `det A = Σ_σ sign σ`, the sum over edge permutations.
* CG-06.3 `card_adjPerms_eq_kekuleCount_sq`: for alternant `G` the number of edge permutations is
  `K²` (each edge permutation is an ordered pair of Kekulé structures).
* CG-06.4 `kekuleCount_eq_zero_of_odd`: an odd number of atoms admits no Kekulé structure.
* CG-06.5 `dewar_longuetHiggins` (**main theorem**): for alternant `G` with the ring condition,
  `det A = (-1)^{n/2} K²` (for odd `n` both sides are `0`).
* CG-06.6 `abs_det_adjMatrix_le_kekuleCount_sq`: for every alternant `G`, `|det A| ≤ K²` (no ring
  condition; e.g. cyclobutadiene has `K = 2` and `det A = 0`).
* CG-06.7 `det_adjMatrix_eq_zero_of_odd`: an odd alternant has `det A = 0` (a non-bonding MO).
* CG-06.8 `det_adjMatrix_modEq_kekuleCount`: for every alternant `G`, `det A ≡ K (mod 2)`; so an
  alternant with an odd number of Kekulé structures has no non-bonding level.

Hypotheses as stated in the source. The 1952 paper treats even alternant hydrocarbons; the
condition used here (bipartite, no ring of size `4m`) is the one under which the identity is
proved in the graph-theory literature, and it is strictly needed: cyclobutadiene (`C₄`) is
alternant with `K = 2` but `det A = 0 ≠ (-1)² · 4`.

Not covered: non-alternant graphs (odd rings; then `det A` is not determined by `K`); the
generalisation `det A = (-1)^{n/2} (K₊ - K₋)²` with signed (parity-class) Kekulé structures for
alternants with `4m` rings; heteroatoms or weighted bonds; Pauling bond orders; any planarity or
benzenoid-specific counting formula for `K`.

Proof sketch. Leibniz: only edge permutations contribute, each with `sign σ`. With a 2-colouring
(starred/unstarred), an edge permutation `σ` maps starred to unstarred atoms and back, so `σ`
restricted to starred atoms and `σ` restricted to unstarred atoms define two perfect matchings
`M₁, M₂`; conversely `(M₁, M₂)` determines `σ`, so there are `K²` edge permutations. Each cycle of
`σ` of length `L ≥ 3` traces a ring of `G` with `L` atoms, and a 2-cycle is a bond; under the
ring condition every cycle length is `≡ 2 (mod 4)`, so with `k` cycles, `n = Σ L ≡ 2k (mod 4)`
and `sign σ = (-1)^{n - k} = (-1)^{n/2}` for every `σ`.

Catalogue: CG-06 (Dewar, Longuet-Higgins 1952).
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `K(G)`: the number of Kekulé structures of `G`, i.e. of perfect matchings (Mathlib
`Subgraph.IsPerfectMatching`: every atom lies in exactly one chosen bond). -/
noncomputable def kekuleCount (G : SimpleGraph V) : ℕ :=
  {M : G.Subgraph | M.IsPerfectMatching}.ncard

/-! ### Determinant as a sum over spanning Sachs subgraphs and over edge permutations -/

/-- **CG-06.1. Sachs form of the determinant.** `det A = (-1)^n Σ (-1)^{c(S)} 2^{r(S)}`, the sum over
the spanning Sachs subgraphs `S` (all `n` atoms covered by disjoint bonds and rings), with `c(S)`
components and `r(S)` rings (CG-05.3 at `k = n`). -/
theorem det_adjMatrix_eq_sum_sachs {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).det = (-1) ^ Fintype.card V *
      ∑ S ∈ (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = Fintype.card V),
        (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S := by
  rw [Matrix.det_eq_sign_charpoly_coeff, ← sachs_coeff G le_rfl, Nat.sub_self]

/-- **CG-06.2. Leibniz form of the determinant.** `det A = Σ_σ sign σ`, the sum over the edge
permutations `σ` (every atom `i` is sent to an atom `σ i` bonded to it). -/
theorem det_adjMatrix_eq_sum_sign {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).det =
      ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i), ((Perm.sign σ : ℤ) : R) := by
  rw [Matrix.det_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [adjMatrix_apply]
  rw [Fintype.prod_boole]
  split_ifs <;> simp [Units.smul_def]

/-! ### Edge permutations of a bipartite graph are pairs of perfect matchings -/

/-- The involution built from a self-inverse map. -/
private def invPerm (f : V → V) (hf : ∀ x, f (f x) = x) : Perm V := ⟨f, f, hf, hf⟩

/-- `σ` on the vertices where `p` holds, `σ⁻¹` elsewhere. -/
private def halfFun (σ : Perm V) (p : V → Prop) [DecidablePred p] (x : V) : V :=
  if p x then σ x else σ⁻¹ x

section Half

variable {G : SimpleGraph V} {p : V → Prop} [DecidablePred p]

omit [Fintype V] [DecidableEq V] in
private lemma halfFun_halfFun (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) {σ : Perm V}
    (hσ : ∀ i, G.Adj (σ i) i) (x : V) : halfFun σ p (halfFun σ p x) = x := by
  unfold halfFun
  by_cases hx : p x
  · have : ¬ p (σ x) := fun h => ((hp _ _ (hσ x)).1 h) hx
    rw [ite_eq_left hx, ite_eq_right this]; exact σ.symm_apply_apply x
  · have hadj : G.Adj x (σ⁻¹ x) := by simpa using hσ (σ⁻¹ x)
    have : p (σ⁻¹ x) := by
      by_contra h
      exact h ((hp _ _ hadj.symm).2 hx)
    rw [ite_eq_right hx, ite_eq_left this]; exact σ.apply_symm_apply x

omit [Fintype V] [DecidableEq V] in
private lemma adj_halfFun {σ : Perm V} (hσ : ∀ i, G.Adj (σ i) i) (x : V) :
    G.Adj (halfFun σ p x) x := by
  unfold halfFun
  split_ifs
  · exact hσ x
  · simpa using (hσ (σ⁻¹ x)).symm

end Half

/-- The adjacency involutions of `G`: involutions `τ` with `τ i` adjacent to `i` for all `i`. -/
private def adjInvolutions (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Perm V) :=
  univ.filter (fun τ : Perm V => ∀ i, G.Adj (τ i) i ∧ τ (τ i) = i)

section Glue

variable {G : SimpleGraph V} {p : V → Prop} [DecidablePred p]

omit [Fintype V] [DecidableEq V] in
private lemma glue_left (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) {τ₁ τ₂ : Perm V}
    (h₁ : ∀ i, G.Adj (τ₁ i) i ∧ τ₁ (τ₁ i) = i) (h₂ : ∀ i, G.Adj (τ₂ i) i ∧ τ₂ (τ₂ i) = i)
    (x : V) :
    (fun y => if p y then τ₂ y else τ₁ y) ((fun y => if p y then τ₁ y else τ₂ y) x) = x := by
  by_cases hx : p x
  · have : ¬ p (τ₁ x) := fun h => (hp _ _ (h₁ x).1).1 h hx
    simp only [ite_eq_left hx, ite_eq_right this, (h₁ x).2]
  · have : p (τ₂ x) := (hp _ _ (h₂ x).1).2 hx
    simp only [ite_eq_right hx, ite_eq_left this, (h₂ x).2]

omit [Fintype V] [DecidableEq V] in
private lemma glue_right (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) {τ₁ τ₂ : Perm V}
    (h₁ : ∀ i, G.Adj (τ₁ i) i ∧ τ₁ (τ₁ i) = i) (h₂ : ∀ i, G.Adj (τ₂ i) i ∧ τ₂ (τ₂ i) = i)
    (x : V) :
    (fun y => if p y then τ₁ y else τ₂ y) ((fun y => if p y then τ₂ y else τ₁ y) x) = x := by
  by_cases hx : p x
  · have : ¬ p (τ₂ x) := fun h => (hp _ _ (h₂ x).1).1 h hx
    simp only [ite_eq_left hx, ite_eq_right this, (h₂ x).2]
  · have : p (τ₁ x) := (hp _ _ (h₁ x).1).2 hx
    simp only [ite_eq_right hx, ite_eq_left this, (h₁ x).2]

/-- For a 2-colouring `p` (adjacent vertices have opposite colours), the edge permutations are
in bijection with ordered pairs of adjacency involutions: `σ ↦ (σ on p, σ off p)`. -/
lemma card_adjPerms_eq_sq_of_parity [DecidableRel G.Adj]
    (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) :
    (univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i)).card = (adjInvolutions G).card ^ 2 := by
  have hnp : ∀ a b, G.Adj a b → (¬ p a ↔ ¬ ¬ p b) := fun a b h => not_congr (hp a b h)
  rw [sq, ← Finset.card_product]
  refine Finset.card_bij'
    (fun σ hσ => (invPerm (halfFun σ p) (halfFun_halfFun hp (mem_filter.1 hσ).2),
      invPerm (halfFun σ (fun x => ¬ p x)) (halfFun_halfFun hnp (mem_filter.1 hσ).2)))
    (fun τ hτ => ⟨fun x => if p x then τ.1 x else τ.2 x, fun y => if p y then τ.2 y else τ.1 y,
      glue_left hp (mem_filter.1 (mem_product.1 hτ).1).2 (mem_filter.1 (mem_product.1 hτ).2).2,
      glue_right hp (mem_filter.1 (mem_product.1 hτ).1).2 (mem_filter.1 (mem_product.1 hτ).2).2⟩)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    have h := (mem_filter.1 hσ).2
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ⟨adj_halfFun h i,
      halfFun_halfFun hp h i⟩⟩, mem_filter.2 ⟨mem_univ _, fun i => ⟨adj_halfFun (p := fun x => ¬ p x) h i,
      halfFun_halfFun hnp h i⟩⟩⟩
  · intro τ hτ
    have h₁ := (mem_filter.1 (mem_product.1 hτ).1).2
    have h₂ := (mem_filter.1 (mem_product.1 hτ).2).2
    refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
    show G.Adj (if p i then τ.1 i else τ.2 i) i
    split_ifs
    · exact (h₁ i).1
    · exact (h₂ i).1
  · intro σ hσ
    ext x
    show (if p x then halfFun σ p x else halfFun σ (fun x => ¬ p x) x) = σ x
    unfold halfFun
    by_cases hx : p x <;> simp [hx]
  · intro τ hτ
    ext x
    · show halfFun _ p x = τ.1 x
      unfold halfFun
      by_cases hx : p x
      · rw [ite_eq_left hx]; show (if p x then τ.1 x else τ.2 x) = τ.1 x; rw [ite_eq_left hx]
      · rw [ite_eq_right hx]; show (if p x then τ.2 x else τ.1 x) = τ.1 x; rw [ite_eq_right hx]
    · show halfFun _ (fun x => ¬ p x) x = τ.2 x
      unfold halfFun
      by_cases hx : p x
      · rw [ite_eq_right (not_not.2 hx)]; show (if p x then τ.2 x else τ.1 x) = τ.2 x; rw [ite_eq_left hx]
      · rw [ite_eq_left hx]; show (if p x then τ.1 x else τ.2 x) = τ.2 x; rw [ite_eq_right hx]

end Glue

/-- The perfect matching of an adjacency involution `τ`: the bonds `{i, τ i}`. -/
private def permSubgraph (G : SimpleGraph V) (τ : Perm V) : G.Subgraph where
  verts := Set.univ
  Adj a b := G.Adj a b ∧ (τ a = b ∨ τ b = a)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

lemma card_adjInvolutions (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjInvolutions G).card = kekuleCount G := by
  rw [kekuleCount, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun τ _ => permSubgraph G τ) ?_ ?_ ?_
  · intro τ hτ
    have h := (mem_filter.1 (mem_coe.1 hτ)).2
    show (permSubgraph G τ).IsPerfectMatching
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    refine ⟨τ v, ⟨(h v).1.symm, Or.inl rfl⟩, ?_⟩
    rintro w ⟨-, hw | hw⟩
    · exact hw.symm
    · rw [← hw, (h w).2]
  · intro τ τ' hτ hτ' heq
    have h := (mem_filter.1 (mem_coe.1 hτ)).2
    have h' := (mem_filter.1 (mem_coe.1 hτ')).2
    ext v
    have hadj : (permSubgraph G τ).Adj v (τ v) := ⟨(h v).1.symm, Or.inl rfl⟩
    have : (permSubgraph G τ').Adj v (τ v) := by
      have heq' : permSubgraph G τ = permSubgraph G τ' := heq
      rw [← heq']; exact hadj
    rcases this.2 with h1 | h1
    · exact h1.symm
    · conv_rhs => rw [← h1]
      rw [(h' _).2]
  · intro M hM
    have hpm : M.IsPerfectMatching := hM
    rw [Subgraph.isPerfectMatching_iff] at hpm
    choose f hf hfu using hpm
    have hff : ∀ x, f (f x) = x := fun x => (hfu (f x) x (hf x).symm).symm
    refine ⟨invPerm f hff, ?_, ?_⟩
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i => ⟨(M.adj_sub (hf i)).symm, hff i⟩⟩)
    · ext a b
      · exact ⟨fun _ => M.edge_vert (hf a), fun _ => Set.mem_univ _⟩
      · show G.Adj a b ∧ (f a = b ∨ f b = a) ↔ M.Adj a b
        constructor
        · rintro ⟨-, h | h⟩
          · exact h ▸ hf a
          · exact (h ▸ hf b).symm
        · intro h
          exact ⟨M.adj_sub h, Or.inl (hfu a b h).symm⟩

/-! ### Cycles of an edge permutation are rings of `G` -/

/-- The walk that follows `f` for `k` steps from `y`. -/
private def iterWalk (G : SimpleGraph V) (f : V → V) (hf : ∀ y, G.Adj y (f y)) :
    (y : V) → (k : ℕ) → G.Walk y (f^[k] y)
  | _, 0 => Walk.nil
  | y, k + 1 => Walk.cons (hf y) (iterWalk G f hf (f y) k)

omit [Fintype V] [DecidableEq V] in
lemma length_iterWalk (G : SimpleGraph V) (f : V → V) (hf : ∀ y, G.Adj y (f y)) (y : V)
    (k : ℕ) : (iterWalk G f hf y k).length = k := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => simp [iterWalk, ih]

omit [Fintype V] [DecidableEq V] in
lemma support_iterWalk (G : SimpleGraph V) (f : V → V) (hf : ∀ y, G.Adj y (f y)) (y : V)
    (k : ℕ) : (iterWalk G f hf y k).support = (List.range (k + 1)).map (fun i => f^[i] y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map]
    simp [iterWalk, ih, Function.comp_def, Function.iterate_succ_apply]

omit [Fintype V] [DecidableEq V] in
lemma edges_iterWalk (G : SimpleGraph V) (f : V → V) (hf : ∀ y, G.Adj y (f y)) (y : V)
    (k : ℕ) : (iterWalk G f hf y k).edges =
      (List.range k).map (fun i => s(f^[i] y, f^[i + 1] y)) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map]
    simp [iterWalk, ih, Function.comp_def, Function.iterate_succ_apply]

omit [Fintype V] [DecidableEq V] in
/-- A cyclic orbit of length `L` of an injective map along the edges of `G` has `L ≡ 2 (mod 4)`
when `G` is bipartite with no ring of size divisible by four. -/
lemma orbit_length_mod_four (G : SimpleGraph V) (hBip : G.IsBipartite)
    (hRing : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length)
    (f : V → V) (hf : ∀ y, G.Adj y (f y)) (hfinj : Function.Injective f) (x : V) (L : ℕ)
    (hL : f^[L] x = x) (hL2 : 2 ≤ L)
    (hinj : ∀ i j, i < L → j < L → f^[i] x = f^[j] x → i = j) : L % 4 = 2 := by
  have hEven : Even L := by
    have := isBipartite_iff_forall_walk_even_length.mp hBip x ((iterWalk G f hf x L).copy rfl hL)
    rwa [Walk.length_copy, length_iterWalk] at this
  obtain ⟨r, hr⟩ := hEven
  rcases Nat.lt_or_ge L 3 with h3 | h3
  · omega
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hend : f^[m] (f x) = x := by rw [← Function.iterate_succ_apply]; exact hL
  let Q : G.Walk (f x) x := (iterWalk G f hf (f x) m).copy rfl hend
  have hcyc : (Walk.cons (hf x) Q).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · rw [Walk.isPath_copy, Walk.isPath_def, support_iterWalk]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      simp only [← Function.iterate_succ_apply] at hij
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hij
      exact hinj i j (by omega) (by omega) (hfinj hij)
    · have hfi : ∀ i, f^[i] (f x) = f^[i + 1] x := fun i => (Function.iterate_succ_apply f i x).symm
      rw [Walk.edges_copy, edges_iterWalk, List.mem_map]
      rintro ⟨i, hi, he⟩
      rw [List.mem_range] at hi
      rw [hfi, hfi] at he
      rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, h2⟩
      · have := hinj (i + 1) 0 (by omega) (by omega) h1
        omega
      · have hi0 := hinj (i + 1) 1 (by omega) (by omega) h1
        have : i = 0 := by omega
        subst this
        have := hinj 2 0 (by omega) (by omega) h2
        omega
  have h4 := hRing x _ hcyc
  rw [Walk.length_cons, Walk.length_copy, length_iterWalk] at h4
  omega

/-- Every cycle of an edge permutation has length `≡ 2 (mod 4)` under the ring condition. -/
lemma mem_cycleType_mod_four (G : SimpleGraph V) (hBip : G.IsBipartite)
    (hRing : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length)
    {σ : Perm V} (hσ : ∀ i, G.Adj (σ i) i) {L : ℕ} (hLmem : L ∈ σ.cycleType) : L % 4 = 2 := by
  rw [Perm.cycleType_def, Multiset.mem_map] at hLmem
  obtain ⟨c, hc, rfl⟩ := hLmem
  obtain ⟨hcyc, hcσ⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  obtain ⟨x, hx⟩ := hcyc.nonempty_support
  have hit : ∀ i, (⇑σ)^[i] x = (c ^ i) x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply,
        hcσ _ (Perm.pow_apply_mem_support.mpr hx)]
  refine orbit_length_mod_four G hBip hRing σ (fun y => (hσ y).symm) σ.injective x _ ?_
    hcyc.two_le_card_support ?_
  · rw [hit]
    simp only [Function.comp_apply]
    rw [← hcyc.orderOf, pow_orderOf_eq_one]
    rfl
  · intro i j hi hj h
    rw [hit, hit] at h
    have hpow : c ^ i = c ^ j := hcyc.pow_eq_pow_iff.mpr ⟨x, Perm.mem_support.mp hx, h⟩
    rw [pow_inj_mod, hcyc.orderOf] at hpow
    simp only [Function.comp_apply] at hi hj
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hpow

omit [Fintype V] [DecidableEq V] in
private lemma multiset_sum_of_mod_four (m : Multiset ℕ) (h : ∀ L ∈ m, L % 4 = 2) :
    ∃ t, m.sum = 2 * Multiset.card m + 4 * t := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨t, ht⟩ := ih (fun L hL => h L (Multiset.mem_cons_of_mem hL))
    have ha := h a (Multiset.mem_cons_self a s)
    refine ⟨t + a / 4, ?_⟩
    rw [Multiset.sum_cons, Multiset.card_cons, ht]
    omega

/-- Under the ring condition every edge permutation has sign `(-1)^{n/2}`. -/
lemma sign_eq_of_adjPerm (G : SimpleGraph V) (hBip : G.IsBipartite)
    (hRing : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length)
    {σ : Perm V} (hσ : ∀ i, G.Adj (σ i) i) :
    (Perm.sign σ : ℤ) = (-1) ^ (Fintype.card V / 2) := by
  have hsupp : σ.support = univ := by
    ext i; simp [Perm.mem_support, (hσ i).ne]
  have hsum : σ.cycleType.sum = Fintype.card V := by
    rw [Perm.sum_cycleType, hsupp, card_univ]
  obtain ⟨t, ht⟩ := multiset_sum_of_mod_four _ (fun L hL => mem_cycleType_mod_four G hBip hRing hσ hL)
  rw [Perm.sign_of_cycleType]
  push_cast
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := Fintype.card V / 2)]
  congr 1
  omega

/-! ### The theorems -/

/-- **CG-06.3. Edge permutations are pairs of Kekulé structures.** For an alternant (bipartite)
graph the number of edge permutations is `K(G)²`. -/
theorem card_adjPerms_eq_kekuleCount_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) :
    (univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i)).card = kekuleCount G ^ 2 := by
  obtain ⟨C⟩ := hBip
  have hp : ∀ a b, G.Adj a b → (C a = 0 ↔ ¬ C b = 0) := by
    intro a b h
    have := C.valid h
    revert this
    generalize C a = u
    generalize C b = w
    revert u w
    decide
  rw [card_adjPerms_eq_sq_of_parity hp, card_adjInvolutions]

omit [DecidableEq V] in
/-- **CG-06.4.** A graph with an odd number of atoms has no Kekulé structure. -/
theorem kekuleCount_eq_zero_of_odd (G : SimpleGraph V) (hOdd : Odd (Fintype.card V)) :
    kekuleCount G = 0 := by
  have : {M : G.Subgraph | M.IsPerfectMatching} = ∅ := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hM
    exact Nat.not_even_iff_odd.2 hOdd hM.even_card
  rw [kekuleCount, this, Set.ncard_empty]

/-- **CG-06.5. Dewar–Longuet-Higgins theorem.** For an alternant (bipartite) graph on `n` atoms in
which no ring (cycle) has a number of atoms divisible by four — so every ring has `4m + 2` atoms —
`det A = (-1)^{n/2} K(G)²`. For odd `n` both sides vanish. -/
theorem dewar_longuetHiggins (G : SimpleGraph V) [DecidableRel G.Adj] (hBip : G.IsBipartite)
    (hRing : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length) :
    (G.adjMatrix ℤ).det = (-1) ^ (Fintype.card V / 2) * (kekuleCount G : ℤ) ^ 2 := by
  have hconst : ∀ σ ∈ univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i),
      Int.cast (R := ℤ) (Perm.sign σ : ℤ) = (-1) ^ (Fintype.card V / 2) := fun σ hσ => by
    rw [Int.cast_id]; exact sign_eq_of_adjPerm G hBip hRing (mem_filter.1 hσ).2
  rw [det_adjMatrix_eq_sum_sign, Finset.sum_congr rfl hconst, Finset.sum_const, card_adjPerms_eq_kekuleCount_sq G hBip, nsmul_eq_mul]
  push_cast
  ring

/-- **CG-06.6.** For every alternant graph (any ring sizes), `|det A| ≤ K(G)²`. -/
theorem abs_det_adjMatrix_le_kekuleCount_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) : |(G.adjMatrix ℤ).det| ≤ (kekuleCount G : ℤ) ^ 2 := by
  rw [det_adjMatrix_eq_sum_sign]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hone : ∀ σ ∈ univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i),
      |Int.cast (R := ℤ) (Perm.sign σ : ℤ)| = 1 := fun σ _ => by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, card_adjPerms_eq_kekuleCount_sq G hBip, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- **CG-06.7.** An alternant graph with an odd number of atoms has `det A = 0`. -/
theorem det_adjMatrix_eq_zero_of_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hOdd : Odd (Fintype.card V)) : (G.adjMatrix ℤ).det = 0 := by
  have := abs_det_adjMatrix_le_kekuleCount_sq G hBip
  rw [kekuleCount_eq_zero_of_odd G hOdd] at this
  simpa using this

/-- **CG-06.8.** For every alternant graph, `det A ≡ K(G) (mod 2)`. -/
theorem det_adjMatrix_modEq_kekuleCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) : (G.adjMatrix ℤ).det ≡ (kekuleCount G : ℤ) [ZMOD 2] := by
  have h1 : (G.adjMatrix ℤ).det ≡ (kekuleCount G : ℤ) ^ 2 [ZMOD 2] := by
    rw [det_adjMatrix_eq_sum_sign, ← Nat.cast_pow, ← card_adjPerms_eq_kekuleCount_sq G hBip,
      Int.modEq_iff_dvd, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun σ _ => ?_
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  have h2 : (kekuleCount G : ℤ) ^ 2 ≡ (kekuleCount G : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    have hd : (2 : ℤ) ∣ (kekuleCount G : ℤ) * ((kekuleCount G : ℤ) - 1) :=
      even_iff_two_dvd.mp (Int.even_mul_pred_self _)
    have he : (kekuleCount G : ℤ) - (kekuleCount G : ℤ) ^ 2 =
        -((kekuleCount G : ℤ) * ((kekuleCount G : ℤ) - 1)) := by ring
    rw [he, dvd_neg]
    exact hd
  exact h1.trans h2

/-- The ring condition holds for every acyclic graph. -/
theorem ringCondition_of_isAcyclic {W : Type*} {G : SimpleGraph W} (h : G.IsAcyclic) :
    ∀ (v : W) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length :=
  by
  intro v p hp
  exact absurd hp (h p)

end Coelestis.ChemicalGraph
