-- YangMillsTarget snapshot of `lattice/Animals.lean` (working repository); text identical to the source except this line and the import lines.
import Counting

/-! # Lattice animals in a graph of bounded degree

`animalBound_of_degree`: if every vertex of the finite graph `G` has degree at most `Δ`, the number of connected
vertex sets of size `n` containing a given vertex is at most `(max 1 (Δ ^ 2)) ^ n`.

Method: a connected set `S` of size `n + 1` containing `v` is the vertex set of a closed walk of length `2 n` from
`v` (grown one vertex at a time: a walk covering `A ⊊ S` passes a vertex `a` with a neighbour `b ∈ S \ A`, and the
detour `a → b → a` is inserted there); the vertex sets of walks of length `m` from `v` number at most `Δ ^ m`. -/

namespace YangMills.Strong
open Classical

variable {V : Type*} [Fintype V]

/-- The vertex sets of the walks of length `m` starting at `v` (a superset of them is enough). -/
noncomputable def walkSets (G : SimpleGraph V) : ℕ → V → Finset (Finset V)
  | 0, v => {{v}}
  | m + 1, v => (Finset.univ.filter (G.Adj v)).biUnion fun w => (walkSets G m w).image (insert v)

theorem card_filter_adj (G : SimpleGraph V) (v : V) :
    (Finset.univ.filter (G.Adj v)).card = (G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

theorem card_walkSets_le (G : SimpleGraph V) (Δ : ℕ) (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) :
    ∀ (m : ℕ) (v : V), (walkSets G m v).card ≤ Δ ^ m
  | 0, v => by simp [walkSets]
  | m + 1, v => by
    simp only [walkSets]
    calc ((Finset.univ.filter (G.Adj v)).biUnion fun w => (walkSets G m w).image (insert v)).card
        ≤ ∑ w ∈ Finset.univ.filter (G.Adj v), ((walkSets G m w).image (insert v)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ Finset.univ.filter (G.Adj v), Δ ^ m :=
          Finset.sum_le_sum fun w _ => Finset.card_image_le.trans (card_walkSets_le G Δ hΔ m w)
      _ = (Finset.univ.filter (G.Adj v)).card * Δ ^ m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * Δ ^ m := Nat.mul_le_mul_right _ (by rw [card_filter_adj]; exact hΔ v)
      _ = Δ ^ (m + 1) := by ring

theorem support_mem_walkSets (G : SimpleGraph V) :
    ∀ {u w : V} (p : G.Walk u w), p.support.toFinset ∈ walkSets G p.length u
  | _, _, .nil => by simp [walkSets]
  | _, _, .cons h p => by
    simp only [walkSets, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, List.toFinset_cons,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, h, _, support_mem_walkSets G p, rfl⟩

omit [Fintype V] in
/-- A connected set is covered by closed walks, grown one vertex at a time. -/
theorem exists_walk_partial (G : SimpleGraph V) (S : Finset V) (hS : (G.induce (S : Set V)).Connected)
    (x : V) (hx : x ∈ S) :
    ∀ k : ℕ, k + 1 ≤ S.card →
      ∃ p : G.Walk x x, p.length = 2 * k ∧ p.support.toFinset ⊆ S ∧ p.support.toFinset.card = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨SimpleGraph.Walk.nil, by simp, by simpa using hx, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hlen, hsub, hcard⟩ := ih (by omega)
    obtain ⟨w, hwS, hwA⟩ : ∃ w ∈ S, w ∉ p.support.toFinset :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨q⟩ := hS.preconnected ⟨x, hx⟩ ⟨w, hwS⟩
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart {a | a.1 ∈ p.support.toFinset}
      (by simp) (by simpa using hwA)
    have hadj : G.Adj d.fst.1 d.snd.1 := d.adj
    have ha : d.fst.1 ∈ p.support := by simpa using hd1
    have hb : d.snd.1 ∉ p.support := by simpa using hd2
    have hspec := p.take_spec ha
    have hmem : ∀ y, y ∈ p.support ↔
        y ∈ (p.takeUntil _ ha).support ∨ y ∈ (p.dropUntil _ ha).support := by
      intro y
      conv_lhs => rw [← hspec]
      exact SimpleGraph.Walk.mem_support_append_iff _ _
    have hl : (p.takeUntil _ ha).length + (p.dropUntil _ ha).length = p.length := by
      conv_rhs => rw [← hspec]
      exact (SimpleGraph.Walk.length_append _ _).symm
    have hsupp : ((p.takeUntil _ ha).append
        (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm (p.dropUntil _ ha)))).support.toFinset
        = insert d.snd.1 p.support.toFinset := by
      ext y
      simp only [List.mem_toFinset, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
        List.mem_cons, Finset.mem_insert, hmem y]
      have h1 : d.fst.1 ∈ (p.takeUntil _ ha).support := SimpleGraph.Walk.end_mem_support _
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl (h ▸ h1))
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨(p.takeUntil _ ha).append
        (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm (p.dropUntil _ ha))), ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
      omega
    · rw [hsupp]
      exact Finset.insert_subset d.snd.2 hsub
    · rw [hsupp, Finset.card_insert_of_notMem (by simpa using hb), hcard]

omit [Fintype V] in
theorem exists_walk_cover (G : SimpleGraph V) (S : Finset V) (hS : (G.induce (S : Set V)).Connected)
    (x : V) (hx : x ∈ S) (n : ℕ) (hn : S.card = n + 1) :
    ∃ p : G.Walk x x, p.length = 2 * n ∧ p.support.toFinset = S := by
  obtain ⟨p, hlen, hsub, hcard⟩ := exists_walk_partial G S hS x hx n hn.ge
  exact ⟨p, hlen, Finset.eq_of_subset_of_card_le hsub (by omega)⟩

theorem animals_succ_subset (G : SimpleGraph V) (v : V) (n : ℕ) :
    animals G v (n + 1) ⊆ walkSets G (2 * n) v := by
  intro S hS
  simp only [animals, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨hv, hc, hconn⟩ := hS
  obtain ⟨p, hlen, hsupp⟩ := exists_walk_cover G S hconn v hv n hc
  rw [← hsupp, ← hlen]
  exact support_mem_walkSets G p

theorem animals_zero (G : SimpleGraph V) (v : V) : animals G v 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  simp only [animals, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨hv, hc, -⟩ := hS
  rw [Finset.card_eq_zero] at hc
  simp [hc] at hv

/-- The constant of the animal bound for maximal degree `Δ`: `max 1 (Δ ^ 2)`. -/
noncomputable def animalConst (Δ : ℕ) : ℝ := max 1 ((Δ : ℝ) ^ 2)

theorem animalBound_of_neighborSet (G : SimpleGraph V) (Δ : ℕ) (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) :
    AnimalBound G (animalConst Δ) := by
  have hK1 : (1 : ℝ) ≤ animalConst Δ := le_max_left _ _
  have hK2 : (Δ : ℝ) ^ 2 ≤ animalConst Δ := le_max_right _ _
  intro v n
  cases n with
  | zero => simp [animals_zero]
  | succ n =>
    have h1 : (animals G v (n + 1)).card ≤ Δ ^ (2 * n) :=
      (Finset.card_le_card (animals_succ_subset G v n)).trans (card_walkSets_le G Δ hΔ _ v)
    calc ((animals G v (n + 1)).card : ℝ) ≤ ((Δ ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((Δ : ℝ) ^ 2) ^ n := by push_cast; rw [pow_mul]
      _ ≤ animalConst Δ ^ n := pow_le_pow_left₀ (by positivity) hK2 n
      _ ≤ animalConst Δ ^ (n + 1) := pow_le_pow_right₀ hK1 (Nat.le_succ n)

/-- **Lattice animals.** In a finite graph of maximal degree at most `Δ`, the number of connected vertex sets of
size `n` containing a given vertex is at most `(max 1 (Δ ^ 2)) ^ n`. -/
theorem animalBound_of_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) : AnimalBound G (animalConst Δ) := by
  apply animalBound_of_neighborSet
  intro v
  have : (G.neighborSet v).ncard = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  rw [this]
  exact hΔ v

end YangMills.Strong
