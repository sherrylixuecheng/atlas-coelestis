import Coelestis.ChemicalGraph.Sachs
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Definition -/

noncomputable def kekuleCount (G : SimpleGraph V) : ℕ :=
  {M : G.Subgraph | M.IsPerfectMatching}.ncard

/-! ### Determinant as a sum over spanning Sachs subgraphs and over edge permutations -/

theorem det_adjMatrix_eq_sum_sachs {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).det = (-1) ^ Fintype.card V *
      ∑ S ∈ (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = Fintype.card V),
        (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S := by
  rw [Matrix.det_eq_sign_charpoly_coeff, ← sachs_coeff G le_rfl, Nat.sub_self]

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
def invPerm (f : V → V) (hf : ∀ x, f (f x) = x) : Perm V := ⟨f, f, hf, hf⟩

/-- `σ` on the vertices where `p` holds, `σ⁻¹` elsewhere. -/
def halfFun (σ : Perm V) (p : V → Prop) [DecidablePred p] (x : V) : V :=
  if p x then σ x else σ⁻¹ x

section Half

variable {G : SimpleGraph V} {p : V → Prop} [DecidablePred p]

lemma halfFun_halfFun (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) {σ : Perm V}
    (hσ : ∀ i, G.Adj (σ i) i) (x : V) : halfFun σ p (halfFun σ p x) = x := by
  unfold halfFun
  by_cases hx : p x
  · have : ¬ p (σ x) := fun h => ((hp _ _ (hσ x)).1 h) hx
    rw [if_pos hx, if_neg this, Perm.inv_apply_self]
  · have hadj : G.Adj x (σ⁻¹ x) := by simpa using hσ (σ⁻¹ x)
    have : p (σ⁻¹ x) := by
      by_contra h
      exact h ((hp _ _ hadj.symm).2 hx)
    rw [if_neg hx, if_pos this, Perm.apply_inv_self]

lemma adj_halfFun {σ : Perm V} (hσ : ∀ i, G.Adj (σ i) i) (x : V) :
    G.Adj (halfFun σ p x) x := by
  unfold halfFun
  split_ifs
  · exact hσ x
  · simpa using (hσ (σ⁻¹ x)).symm

end Half

/-- The adjacency involutions of `G`: involutions `τ` with `τ i` adjacent to `i` for all `i`. -/
def adjInvolutions (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Perm V) :=
  univ.filter (fun τ : Perm V => ∀ i, G.Adj (τ i) i ∧ τ (τ i) = i)

section Glue

variable {G : SimpleGraph V} {p : V → Prop} [DecidablePred p]

lemma glue_left (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) {τ₁ τ₂ : Perm V}
    (h₁ : ∀ i, G.Adj (τ₁ i) i ∧ τ₁ (τ₁ i) = i) (h₂ : ∀ i, G.Adj (τ₂ i) i ∧ τ₂ (τ₂ i) = i)
    (x : V) :
    (fun y => if p y then τ₂ y else τ₁ y) ((fun y => if p y then τ₁ y else τ₂ y) x) = x := by
  by_cases hx : p x
  · have : ¬ p (τ₁ x) := fun h => (hp _ _ (h₁ x).1).1 h hx
    simp only [if_pos hx, if_neg this, (h₁ x).2]
  · have : p (τ₂ x) := (hp _ _ (h₂ x).1).2 hx
    simp only [if_neg hx, if_pos this, (h₂ x).2]

lemma glue_right (hp : ∀ a b, G.Adj a b → (p a ↔ ¬ p b)) {τ₁ τ₂ : Perm V}
    (h₁ : ∀ i, G.Adj (τ₁ i) i ∧ τ₁ (τ₁ i) = i) (h₂ : ∀ i, G.Adj (τ₂ i) i ∧ τ₂ (τ₂ i) = i)
    (x : V) :
    (fun y => if p y then τ₁ y else τ₂ y) ((fun y => if p y then τ₂ y else τ₁ y) x) = x := by
  by_cases hx : p x
  · have : ¬ p (τ₂ x) := fun h => (hp _ _ (h₂ x).1).1 h hx
    simp only [if_pos hx, if_neg this, (h₂ x).2]
  · have : p (τ₁ x) := (hp _ _ (h₁ x).1).2 hx
    simp only [if_neg hx, if_pos this, (h₁ x).2]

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
      halfFun_halfFun hp h i⟩⟩, mem_filter.2 ⟨mem_univ _, fun i => ⟨adj_halfFun h i,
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
      · rw [if_pos hx]; show (if p x then τ.1 x else τ.2 x) = τ.1 x; rw [if_pos hx]
      · rw [if_neg hx]; show (if p x then τ.2 x else τ.1 x) = τ.1 x; rw [if_neg hx]
    · show halfFun _ (fun x => ¬ p x) x = τ.2 x
      unfold halfFun
      by_cases hx : p x
      · rw [if_neg (not_not.2 hx)]; show (if p x then τ.2 x else τ.1 x) = τ.2 x; rw [if_pos hx]
      · rw [if_pos hx]; show (if p x then τ.1 x else τ.2 x) = τ.2 x; rw [if_neg hx]

end Glue

/-- The perfect matching of an adjacency involution `τ`: the bonds `{i, τ i}`. -/
def permSubgraph (G : SimpleGraph V) (τ : Perm V) : G.Subgraph where
  verts := Set.univ
  Adj a b := G.Adj a b ∧ (τ a = b ∨ τ b = a)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩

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
    have hff : ∀ x, f (f x) = x := fun x => (hfu (f x) x (hf x).symm)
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

end Coelestis.ChemicalGraph
