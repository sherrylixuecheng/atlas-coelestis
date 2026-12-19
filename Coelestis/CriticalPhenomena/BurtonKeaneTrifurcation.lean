import Coelestis.CriticalPhenomena.HarrisArmBound

/-!
# Burton–Keane: at most one infinite cluster on the square lattice (CP-17)

The Burton–Keane theorem: for Bernoulli bond percolation on `ℤ²` at density `0 < p < 1`, there is
almost surely at most one infinite open cluster. This is the uniqueness input of Zhang's proof of
Harris's theorem `θ(1/2) = 0` (CP-17).

**Setting.** Configurations `ω : gridGraphZ2.edgeSet → Bool` under PaperLib's product measure
`gridGraphZ2.bondMeasure p`; the events `squareAtLeastInf k` ("at least `k` distinct infinite open
clusters") of `Coelestis.CriticalPhenomena.BurtonKeane`, where the cases `2 ≤ K < ∞` were already
excluded (`squareAtLeastInf_two_real_eq_zero_or_forall_eq_one`, which uses `p > 0`). This file
excludes `K = ∞`, which uses `p < 1`. No hypothesis beyond `0 < p < 1` is assumed.

**Main results.**

* `card_add_two_le_of_isBranchPoint` (deterministic, any graph): if every vertex of a finite set
  `S` is a branch point relative to a finite set `Y` (three neighbours, pairwise disconnected
  once the point is removed, each joined to `Y`), then `S = ∅` or `|S| + 2 ≤ |Y|`.
* `card_filter_bkTrif_le`: every configuration has at most `8n + 8` trifurcations in `[-n, n]²`.
* `bondMeasure_bkTrif_eq_zero`: at every density the origin is a trifurcation with probability
  zero (translation invariance `bondMeasure_bkTrif_eq` and the count give
  `(2n + 1)² · P(trifurcation) ≤ 8n + 8` for all `n`).
* `bk_exists_modification`: three infinite, pairwise distinct clusters of the bonds outside a box,
  attached next to the box, are joined by a fixed prescription of the bonds touching the box into
  a configuration with a trifurcation in the box (a path through the box between two of them, and
  a walk from the third to its first hit on that path).
* `bondMeasure_squareAtLeastInf_three_eq_zero`: for `0 < p < 1`, `P(at least three infinite
  clusters) = 0`, by finite energy (`pow_card_mul_measureReal_bkConfigSet_le`, factor
  `min(p, 1 - p)` per prescribed bond).
* `burtonKeane_square`: for `0 < p < 1`, `P(squareAtLeastInf 2) = 0`.
* `burtonKeane_dual_half`: at `p = 1/2` the dual configuration (PaperLib's
  `planarDualConfigEquiv`, which maps the critical measure to itself) almost surely has no two
  distinct infinite clusters.
* `harrisKesten_of_harrisPlanarSeparation`: CP-17 (`θ(1/2) = 0` and `p_c = 1/2`) follows from the
  deterministic planar statement `HarrisPlanarSeparation n` on arbitrarily large boxes.

**Proof sketch.** If three infinite clusters occur with positive probability, some box sees three
of them from outside with positive probability; prescribing the finitely many bonds touching the
box creates a trifurcation, which by finite energy has positive probability, contradicting the
counting bound. With the `0, 1, ∞` dichotomy this leaves at most one infinite cluster.

**Not covered.** The planar separation lemma `HarrisPlanarSeparation n` (Zhang's topological
step: with all four exterior primal arms and all four exterior dual arms of the box present, a
primal open path joining the left and right arms separates the top and bottom dual arms, so there
are two infinite primal or two infinite dual clusters). It is a deterministic statement about
paths in the square lattice and its dual and is not proved here; it needs a discrete Jordan-type
separation theorem for bi-infinite primal and dual paths that is not available in Mathlib or
PaperLib (PaperLib's `rectLRCrossing_or_planarDualConfigEquiv_rectDualTBCrossing` gives only the
existence direction of the crossing duality). CP-17 itself is therefore not completed here.
-/

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid
open scoped ENNReal

/-! ### Branch points and the counting lemma -/

section Branch

variable {V : Type*}

/-- The graph `G` with every edge at `t` removed. -/
def bkAvoid (G : SimpleGraph V) (t : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ t ∧ v ≠ t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- The graph `G` with only the edges having both endpoints in `W`. -/
def bkRestrict (G : SimpleGraph V) (W : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ W ∧ v ∈ W
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

theorem bkAvoid_mono {G H : SimpleGraph V} (hle : G ≤ H) (t : V) : bkAvoid G t ≤ bkAvoid H t :=
  fun _ _ h ↦ ⟨hle h.1, h.2⟩

theorem bkRestrict_le (G : SimpleGraph V) (W : Set V) : bkRestrict G W ≤ G := fun _ _ h ↦ h.1

/-- In `bkAvoid G t` the vertex `t` is isolated. -/
theorem eq_of_bkAvoid_reachable {G : SimpleGraph V} {t x : V}
    (h : (bkAvoid G t).Reachable t x) : x = t := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ => exact absurd rfl hadj.2.1

/-- `t` is a branch point of `G` relative to the finite set `Y`: `t ∉ Y`, and `t` has three
neighbours that are pairwise disconnected once `t` is removed, each joined to `Y` without
passing through `t`. -/
def IsBranchPoint (G : SimpleGraph V) (Y : Finset V) (t : V) : Prop :=
  t ∉ Y ∧ ∃ a : Fin 3 → V, (∀ i, G.Adj t (a i)) ∧
    (∀ i, ∃ y ∈ Y, (bkAvoid G t).Reachable (a i) y) ∧
    ∀ i j, i ≠ j → ¬ (bkAvoid G t).Reachable (a i) (a j)

/-- The four parts of the vertex set cut out by a branch point `t` with neighbours `a`: the three
branches `some i`, and everything else `none`. -/
def bkPart (G : SimpleGraph V) (t : V) (a : Fin 3 → V) : Option (Fin 3) → Set V
  | some i => {v | (bkAvoid G t).Reachable (a i) v}
  | none => {v | ∀ i, ¬ (bkAvoid G t).Reachable (a i) v}

/-- Each part is closed under reachability avoiding `t`. -/
theorem bkPart_closed (G : SimpleGraph V) (t : V) (a : Fin 3 → V) (k : Option (Fin 3))
    {x y : V} (hx : x ∈ bkPart G t a k) (hxy : (bkAvoid G t).Reachable x y) :
    y ∈ bkPart G t a k := by
  cases k with
  | some i => exact Reachable.trans hx hxy
  | none => exact fun i hi ↦ hx i (hi.trans hxy.symm)

theorem bkPart_disjoint (G : SimpleGraph V) (t : V) (a : Fin 3 → V)
    (hsep : ∀ i j, i ≠ j → ¬ (bkAvoid G t).Reachable (a i) (a j))
    {k l : Option (Fin 3)} (hkl : k ≠ l) {x : V} (hk : x ∈ bkPart G t a k)
    (hl : x ∈ bkPart G t a l) : False := by
  cases k with
  | none =>
    cases l with
    | none => exact hkl rfl
    | some j => exact hk j hl
  | some i =>
    cases l with
    | none => exact hl i hk
    | some j =>
      have hij : i ≠ j := fun h ↦ hkl (congrArg some h)
      exact hsep i j hij (hk.trans hl.symm)

theorem bkPart_cover (G : SimpleGraph V) (t : V) (a : Fin 3 → V) (x : V) :
    ∃ k, x ∈ bkPart G t a k := by
  by_cases h : ∃ i, (bkAvoid G t).Reachable (a i) x
  · obtain ⟨i, hi⟩ := h
    exact ⟨some i, hi⟩
  · push Not at h
    exact ⟨none, h⟩

open Classical in
/-- Walks avoiding a branch point `s` inside a part stay in the restricted graph until they reach
`t`. -/
theorem bk_lift_walk [DecidableEq V] {G : SimpleGraph V} {Y : Finset V} {t s : V} {a : Fin 3 → V}
    {k : Option (Fin 3)} (htY : t ∉ Y) (hst : s ≠ t) :
    ∀ {x y : V} (_ : (bkAvoid G s).Walk x y), x ∈ insert t (bkPart G t a k) → y ∈ Y →
      ∃ y' ∈ insert t (Y.filter (· ∈ bkPart G t a k)),
        (bkAvoid (bkRestrict G (insert t (bkPart G t a k))) s).Reachable x y' := by
  intro x y w
  induction w with
  | nil =>
    intro hx hy
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact absurd hy htY
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hx'⟩), Reachable.refl _⟩
  | @cons x z y h w ih =>
    intro hx hy
    by_cases hxt : x = t
    · subst hxt
      exact ⟨x, Finset.mem_insert_self _ _, Reachable.refl _⟩
    have hxk : x ∈ bkPart G t a k := (Set.mem_insert_iff.mp hx).resolve_left hxt
    by_cases hzt : z = t
    · subst hzt
      have hadj : (bkAvoid (bkRestrict G (insert z (bkPart G z a k))) s).Adj x z :=
        ⟨⟨h.1, hx, Set.mem_insert _ _⟩, h.2.1, h.2.2⟩
      exact ⟨z, Finset.mem_insert_self _ _, hadj.reachable⟩
    · have hzk : z ∈ bkPart G t a k :=
        bkPart_closed G t a k hxk (show (bkAvoid G t).Adj x z from ⟨h.1, hxt, hzt⟩).reachable
      obtain ⟨y', hy', hr⟩ := ih (Set.mem_insert_of_mem _ hzk) hy
      have hadj : (bkAvoid (bkRestrict G (insert t (bkPart G t a k))) s).Adj x z :=
        ⟨⟨h.1, hx, Set.mem_insert_of_mem _ hzk⟩, h.2.1, h.2.2⟩
      exact ⟨y', hy', hadj.reachable.trans hr⟩

open Classical in
/-- A branch point inside a part is a branch point of the restricted graph. -/
theorem isBranchPoint_restrict [DecidableEq V] {G : SimpleGraph V} {Y : Finset V} {t s : V} {a : Fin 3 → V}
    {k : Option (Fin 3)} (htY : t ∉ Y) (hst : s ≠ t) (hsk : s ∈ bkPart G t a k)
    (hs : IsBranchPoint G Y s) :
    IsBranchPoint (bkRestrict G (insert t (bkPart G t a k)))
      (insert t (Y.filter (· ∈ bkPart G t a k))) s := by
  obtain ⟨hsY, b, hadj, hreach, hsep⟩ := hs
  have hbmem : ∀ i, b i ∈ insert t (bkPart G t a k) := by
    intro i
    by_cases hbt : b i = t
    · rw [hbt]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _
        (bkPart_closed G t a k hsk (show (bkAvoid G t).Adj s (b i) from ⟨hadj i, hst, hbt⟩).reachable)
  refine ⟨?_, b, fun i ↦ ⟨hadj i, Set.mem_insert_of_mem _ hsk, hbmem i⟩, fun i ↦ ?_,
    fun i j hij hr ↦ hsep i j hij (hr.mono (bkAvoid_mono (bkRestrict_le _ _) s))⟩
  · rw [Finset.mem_insert, Finset.mem_filter]
    rintro (h | ⟨h, _⟩)
    · exact hst h
    · exact hsY h
  · obtain ⟨y, hy, ⟨w⟩⟩ := hreach i
    exact bk_lift_walk htY hst w (hbmem i) hy

open Classical in
/-- **Branch-point counting.** If every vertex of the finite set `S` is a branch point of `G`
relative to `Y`, then `S` is empty or `|S| + 2 ≤ |Y|`. -/
theorem card_add_two_le_of_isBranchPoint [DecidableEq V] :
    ∀ (n : ℕ) (G : SimpleGraph V) (Y S : Finset V), S.card ≤ n →
      (∀ t ∈ S, IsBranchPoint G Y t) → S = ∅ ∨ S.card + 2 ≤ Y.card := by
  intro n
  induction n with
  | zero =>
    intro G Y S hS _
    exact Or.inl (Finset.card_eq_zero.mp (Nat.le_zero.mp hS))
  | succ n ih =>
    intro G Y S hS hbr
    rcases S.eq_empty_or_nonempty with hSe | ⟨t, ht⟩
    · exact Or.inl hSe
    right
    obtain ⟨htY, a, hadj, hreach, hsep⟩ := hbr t ht
    let P := bkPart G t a
    let Yk : Option (Fin 3) → Finset V := fun k ↦ Y.filter (· ∈ P k)
    let Sk : Option (Fin 3) → Finset V := fun k ↦ (S.filter (· ∈ P k)).erase t
    -- the induction hypothesis on each part
    have hpart : ∀ k, Sk k = ∅ ∨ (Sk k).card + 1 ≤ (Yk k).card := by
      intro k
      have hcard : (Sk k).card ≤ n := by
        have hsub : Sk k ⊆ S.erase t := Finset.erase_subset_erase t (Finset.filter_subset _ _)
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ht] at this
        omega
      have hbr' : ∀ s ∈ Sk k, IsBranchPoint (bkRestrict G (insert t (P k)))
          (insert t (Yk k)) s := by
        intro s hs
        obtain ⟨hst, hs'⟩ := Finset.mem_erase.mp hs
        obtain ⟨hsS, hsk⟩ := Finset.mem_filter.mp hs'
        exact isBranchPoint_restrict htY hst hsk (hbr s hsS)
      rcases ih _ _ _ hcard hbr' with h | h
      · exact Or.inl h
      · right
        have htYk : t ∉ Yk k := fun h ↦ htY (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem htYk] at h
        omega
    have hYsome : ∀ i, (Sk (some i)).card + 1 ≤ (Yk (some i)).card := by
      intro i
      obtain ⟨y, hy, hr⟩ := hreach i
      have hyk : y ∈ Yk (some i) := Finset.mem_filter.mpr ⟨hy, hr⟩
      rcases hpart (some i) with h | h
      · rw [h, Finset.card_empty]
        exact Finset.card_pos.mpr ⟨y, hyk⟩
      · exact h
    have hYnone : (Sk none).card ≤ (Yk none).card := by
      rcases hpart none with h | h
      · rw [h, Finset.card_empty]; exact Nat.zero_le _
      · omega
    -- the parts of `Y` are disjoint
    have hYsum : ∑ k, (Yk k).card ≤ Y.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun k _ ↦ Finset.filter_subset _ _)
      · intro k _ l _ hkl
        refine Finset.disjoint_left.mpr fun x hxk hxl ↦ ?_
        exact bkPart_disjoint G t a hsep hkl (Finset.mem_filter.mp hxk).2
          (Finset.mem_filter.mp hxl).2
    -- `S` is covered by `t` and the parts
    have hScover : S ⊆ insert t (Finset.univ.biUnion Sk) := by
      intro s hs
      by_cases hst : s = t
      · rw [hst]; exact Finset.mem_insert_self _ _
      · obtain ⟨k, hk⟩ := bkPart_cover G t a s
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_erase.mpr ⟨hst, Finset.mem_filter.mpr ⟨hs, hk⟩⟩⟩)
    have hSle : S.card ≤ 1 + ∑ k, (Sk k).card := by
      calc S.card ≤ (insert t (Finset.univ.biUnion Sk)).card := Finset.card_le_card hScover
        _ ≤ (Finset.univ.biUnion Sk).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ k, (Sk k).card) + 1 := by
          have := Finset.card_biUnion_le (s := Finset.univ) (t := Sk)
          omega
        _ = 1 + ∑ k, (Sk k).card := by ring
    rw [Fintype.sum_option] at hSle hYsum
    have hsome : ∑ i : Fin 3, ((Sk (some i)).card + 1) ≤ ∑ i : Fin 3, (Yk (some i)).card :=
      Finset.sum_le_sum fun i _ ↦ hYsome i
    rw [Finset.sum_add_distrib] at hsome
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at hsome
    omega

end Branch

/-! ### Trifurcations -/

section Trifurcation

variable {V : Type*}

/-- `v` is a **trifurcation** of `H`: it has three neighbours whose clusters after removing `v`
are infinite and pairwise distinct. -/
def IsTrifurcation (H : SimpleGraph V) (v : V) : Prop :=
  ∃ a : Fin 3 → V, (∀ i, H.Adj v (a i)) ∧
    (∀ i j, i ≠ j → ¬ (bkAvoid H v).Reachable (a i) (a j)) ∧
    ∀ i, {x | (bkAvoid H v).Reachable (a i) x}.Infinite

/-- An isomorphism carries `bkAvoid H v` to `bkAvoid H' (φ v)`. -/
def bkAvoidIso {W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W} (φ : H ≃g H') (v : V) :
    bkAvoid H v ≃g bkAvoid H' (φ v) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro x y
    show (H'.Adj (φ x) (φ y) ∧ φ x ≠ φ v ∧ φ y ≠ φ v) ↔ (H.Adj x y ∧ x ≠ v ∧ y ≠ v)
    rw [φ.map_adj_iff, φ.injective.ne_iff, φ.injective.ne_iff]

theorem IsTrifurcation.map_iso {W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}
    (φ : H ≃g H') {v : V} (h : IsTrifurcation H v) : IsTrifurcation H' (φ v) := by
  obtain ⟨a, hadj, hsep, hinf⟩ := h
  refine ⟨fun i ↦ φ (a i), fun i ↦ φ.map_adj_iff.mpr (hadj i), fun i j hij hr ↦ ?_, fun i ↦ ?_⟩
  · exact hsep i j hij ((Iso.reachable_iff (φ := bkAvoidIso φ v)).mp hr)
  · refine Set.Infinite.mono ?_ ((hinf i).image φ.injective.injOn)
    rintro _ ⟨x, hx, rfl⟩
    exact (Iso.reachable_iff (φ := bkAvoidIso φ v)).mpr hx

theorem isTrifurcation_iso_iff {W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}
    (φ : H ≃g H') (v : V) : IsTrifurcation H' (φ v) ↔ IsTrifurcation H v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso φ⟩
  have := h.map_iso φ.symm
  rwa [RelIso.symm_apply_apply] at this

/-- **A trifurcation from three closed sets.** If `X i` contains `a i`, avoids `v`, is closed under
adjacency except towards `v`, does not contain the other `a j`, and the cluster of `a i` after
removing `v` is infinite, then `v` is a trifurcation. -/
theorem isTrifurcation_of_sets {H : SimpleGraph V} {v : V} (a : Fin 3 → V) (X : Fin 3 → Set V)
    (hadj : ∀ i, H.Adj v (a i)) (hmem : ∀ i, a i ∈ X i)
    (hclosed : ∀ i x y, x ∈ X i → y ≠ v → H.Adj x y → y ∈ X i)
    (hout : ∀ i j, i ≠ j → a j ∉ X i)
    (hinf : ∀ i, {x | (bkAvoid H v).Reachable (a i) x}.Infinite) : IsTrifurcation H v := by
  refine ⟨a, hadj, fun i j hij hr ↦ ?_, hinf⟩
  obtain ⟨w⟩ := hr
  have key : ∀ {x y : V} (w : (bkAvoid H v).Walk x y), x ∈ X i → y ∈ X i := by
    intro x y w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx ↦ ih (hclosed i _ _ hx h.2.2 h.1)
  exact hout i j hij (key w (hmem i))

end Trifurcation

/-! ### Trifurcations of the square lattice: events, translation invariance, counting -/

/-- The event that `v` is a trifurcation of the open graph. -/
def bkTrif (v : ℤ × ℤ) : Set HarrisConfig :=
  {ω | IsTrifurcation (gridGraphZ2.bondOpenGraph ω) v}

open Classical in
/-- Close every bond at `v`. -/
noncomputable def bkCloseAt (v : ℤ × ℤ) (ω : HarrisConfig) : HarrisConfig :=
  fun e ↦ if v ∈ (e : Sym2 (ℤ × ℤ)) then false else ω e

theorem measurable_bkCloseAt (v : ℤ × ℤ) : Measurable (bkCloseAt v) := by
  classical
  refine Measurable.of_eval fun e ↦ ?_
  by_cases h : v ∈ (e : Sym2 (ℤ × ℤ))
  · simp only [bkCloseAt, h, ↓reduceIte]
    exact measurable_const
  · simp only [bkCloseAt, h, ↓reduceIte]
    exact measurable_pi_apply e

theorem bkAvoid_bondOpenGraph (v : ℤ × ℤ) (ω : HarrisConfig) :
    bkAvoid (gridGraphZ2.bondOpenGraph ω) v = gridGraphZ2.bondOpenGraph (bkCloseAt v ω) := by
  ext x y
  show ((∃ h : gridGraphZ2.Adj x y, ω ⟨s(x, y), _⟩ = true) ∧ x ≠ v ∧ y ≠ v) ↔
    ∃ h : gridGraphZ2.Adj x y, bkCloseAt v ω ⟨s(x, y), _⟩ = true
  have hmem : v ∈ s(x, y) ↔ v = x ∨ v = y := Sym2.mem_iff
  constructor
  · rintro ⟨⟨h, hω⟩, hx, hy⟩
    refine ⟨h, ?_⟩
    have : v ∉ s(x, y) := by
      rw [hmem]; rintro (rfl | rfl)
      · exact hx rfl
      · exact hy rfl
    simp only [bkCloseAt, this, ↓reduceIte]
    exact hω
  · rintro ⟨h, hω⟩
    by_cases hv : v ∈ s(x, y)
    · simp only [bkCloseAt, hv, ↓reduceIte] at hω
      exact absurd hω Bool.false_ne_true
    · simp only [bkCloseAt, hv, ↓reduceIte] at hω
      refine ⟨⟨h, hω⟩, fun hx ↦ hv (hmem.mpr (Or.inl hx.symm)),
        fun hy ↦ hv (hmem.mpr (Or.inr hy.symm))⟩

theorem measurableSet_bkTrif (v : ℤ × ℤ) : MeasurableSet (bkTrif v) := by
  have heq : bkTrif v = ⋃ a : Fin 3 → ℤ × ℤ,
      (⋂ i, {ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj v (a i)}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), bkCloseAt v ⁻¹' (gridGraphZ2.bondConnEvent (a i) (a j))ᶜ) ∩
      (⋂ i, bkCloseAt v ⁻¹' gridGraphZ2.bondInfClusterEvent (a i)) := by
    ext ω
    simp only [bkTrif, IsTrifurcation, bkAvoid_bondOpenGraph, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      SimpleGraph.mem_bondConnEvent, SimpleGraph.mem_bondInfClusterEvent,
      SimpleGraph.bondCluster_def, and_assoc]
  rw [heq]
  refine MeasurableSet.iUnion fun a ↦ (MeasurableSet.inter (MeasurableSet.iInter fun i ↦
    measurableSet_harrisOpenAdj v (a i)) (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter
      fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)).inter (MeasurableSet.iInter fun i ↦ ?_)
  · exact (gridGraphZ2.measurableSet_bondConnEvent (a i) (a j)).compl.preimage
      (measurable_bkCloseAt v)
  · exact (gridGraphZ2.measurableSet_bondInfClusterEvent (a i)).preimage (measurable_bkCloseAt v)

/-- The translation of the square lattice by `t`. -/
def bkTranslate (t : ℤ × ℤ) : gridGraphZ2 ≃g gridGraphZ2 where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t
  map_rel_iff' := gridGraphZ2_adj_add_iff t _ _

/-- A configuration pulled back along a lattice automorphism. -/
def bkPull (φ : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) : HarrisConfig :=
  fun e ↦ ω (φ.toHom.mapEdgeSet e)

theorem measurable_bkPull (φ : gridGraphZ2 ≃g gridGraphZ2) : Measurable (bkPull φ) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (φ.toHom.mapEdgeSet e)

theorem map_bkPull (φ : gridGraphZ2 ≃g gridGraphZ2) (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).map (bkPull φ) = gridGraphZ2.bondMeasure p := by
  rw [SimpleGraph.bondMeasure_def]
  exact map_precomp_bernoulliHomMeasure (Hom.mapEdgeSet.injective φ.toHom φ.injective) p

theorem bkPull_open_adj (φ : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) (a b : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (bkPull φ ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj (φ a) (φ b) := by
  rw [SimpleGraph.bondOpenGraph_adj, SimpleGraph.bondOpenGraph_adj]
  constructor
  · rintro ⟨hab, hω⟩
    exact ⟨φ.map_adj_iff.mpr hab, hω⟩
  · rintro ⟨hab', hω⟩
    exact ⟨φ.map_adj_iff.mp hab', hω⟩

/-- The automorphism is an isomorphism between the open graphs of `bkPull φ ω` and `ω`. -/
def bkPullOpenIso (φ : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) :
    gridGraphZ2.bondOpenGraph (bkPull φ ω) ≃g gridGraphZ2.bondOpenGraph ω where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {a b} ↦ (bkPull_open_adj φ ω a b).symm

theorem bkPull_preimage_bkTrif (φ : gridGraphZ2 ≃g gridGraphZ2) (v : ℤ × ℤ) :
    bkPull φ ⁻¹' bkTrif v = bkTrif (φ v) := by
  ext ω
  exact (isTrifurcation_iso_iff (bkPullOpenIso φ ω) v).symm

/-- **Translation invariance.** Every vertex is a trifurcation with the same probability. -/
theorem bondMeasure_bkTrif_eq (p : unitInterval) (v : ℤ × ℤ) :
    gridGraphZ2.bondMeasure p (bkTrif v) = gridGraphZ2.bondMeasure p (bkTrif (0, 0)) := by
  have hv : bkTranslate v (0, 0) = v := zero_add v
  rw [← hv, ← bkPull_preimage_bkTrif, ← Measure.map_apply (measurable_bkPull _)
    (measurableSet_bkTrif _), map_bkPull]

/-! #### Counting trifurcations in a box -/

/-- The box `[-n, n]²` as a finset. -/
def bkBox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

theorem mem_bkBox {n : ℕ} {v : ℤ × ℤ} : v ∈ bkBox n ↔ v ∈ squareBox n := by
  simp only [bkBox, Finset.mem_product, Finset.mem_Icc, squareBox, Set.mem_ofPred_eq]
  omega

theorem card_bkBox (n : ℕ) : (bkBox n).card = (2 * n + 1) ^ 2 := by
  rw [bkBox, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem bkBox_subset_succ (n : ℕ) : bkBox n ⊆ bkBox (n + 1) := fun v hv ↦ by
  rw [mem_bkBox] at hv ⊢
  exact ⟨by have := hv.1; omega, by have := hv.2; omega⟩

theorem mem_squareBox_succ_of_adj {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ squareBox n)
    (hadj : gridGraphZ2.Adj x y) : y ∈ squareBox (n + 1) := by
  have h : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 := hadj
  have hx' : x.1.natAbs ≤ n ∧ x.2.natAbs ≤ n := hx
  show y.1.natAbs ≤ n + 1 ∧ y.2.natAbs ≤ n + 1
  omega

/-- **First exit.** A walk avoiding `v` from a vertex of `[-n-1, n+1]²` to a vertex outside
`[-n, n]²` reaches the layer `[-n-1, n+1]² \ [-n, n]²` inside `[-n-1, n+1]²`. -/
theorem bk_exit_walk {ω : HarrisConfig} {n : ℕ} {v : ℤ × ℤ} :
    ∀ {z x : ℤ × ℤ} (_ : (bkAvoid (gridGraphZ2.bondOpenGraph ω) v).Walk z x),
      z ∈ squareBox (n + 1) → x ∉ squareBox n → ∃ y, y ∈ squareBox (n + 1) ∧ y ∉ squareBox n ∧
        (bkAvoid (bkRestrict (gridGraphZ2.bondOpenGraph ω) (squareBox (n + 1))) v).Reachable z y := by
  intro z x w
  induction w with
  | nil => exact fun hz hx ↦ ⟨_, hz, hx, Reachable.refl _⟩
  | @cons z z' x h w ih =>
    intro hz hx
    by_cases hzn : z ∈ squareBox n
    · have hz' : z' ∈ squareBox (n + 1) :=
        mem_squareBox_succ_of_adj hzn (gridGraphZ2.bondOpenGraph_le ω h.1)
      obtain ⟨y, hy1, hy2, hr⟩ := ih hz' hx
      have hadj : (bkAvoid (bkRestrict (gridGraphZ2.bondOpenGraph ω) (squareBox (n + 1))) v).Adj
          z z' := ⟨⟨h.1, hz, hz'⟩, h.2.1, h.2.2⟩
      exact ⟨y, hy1, hy2, hadj.reachable.trans hr⟩
    · exact ⟨z, hz, hzn, Reachable.refl _⟩

open Classical in
/-- **Deterministic counting.** In every configuration the box `[-n, n]²` contains at most
`8n + 8` trifurcations. -/
theorem card_filter_bkTrif_le (ω : HarrisConfig) (n : ℕ) :
    ((bkBox n).filter (fun v ↦ ω ∈ bkTrif v)).card ≤ 8 * n + 8 := by
  set S := (bkBox n).filter (fun v ↦ ω ∈ bkTrif v)
  set Y := bkBox (n + 1) \ bkBox n
  have hY : Y.card = 8 * n + 8 := by
    rw [Finset.card_sdiff_of_subset (bkBox_subset_succ n), card_bkBox, card_bkBox]
    have hle : (2 * n + 1) ^ 2 ≤ (2 * (n + 1) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [Nat.sub_eq_iff_eq_add hle]
    ring
  have hbr : ∀ v ∈ S, IsBranchPoint (bkRestrict (gridGraphZ2.bondOpenGraph ω) (squareBox (n + 1)))
      Y v := by
    intro v hv
    obtain ⟨hvB, a, hadj, hsep, hinf⟩ := Finset.mem_filter.mp hv
    have hvB' : v ∈ squareBox n := mem_bkBox.mp hvB
    have ha : ∀ i, a i ∈ squareBox (n + 1) := fun i ↦
      mem_squareBox_succ_of_adj hvB' (gridGraphZ2.bondOpenGraph_le ω (hadj i))
    refine ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hvB, a,
      fun i ↦ ⟨hadj i, mem_squareBox_succ_of_adj hvB' (gridGraphZ2.bondOpenGraph_le ω
        (hadj i)) |> fun _ ↦ (show v ∈ squareBox (n + 1) from
          (mem_bkBox.mp (bkBox_subset_succ n hvB))), ha i⟩, fun i ↦ ?_,
      fun i j hij hr ↦ hsep i j hij (hr.mono (bkAvoid_mono (bkRestrict_le _ _) v))⟩
    obtain ⟨x, hx, hxB⟩ := ((hinf i).sdiff (squareBox_finite n)).nonempty
    obtain ⟨w⟩ := (show (bkAvoid (gridGraphZ2.bondOpenGraph ω) v).Reachable (a i) x from hx)
    obtain ⟨y, hy1, hy2, hr⟩ := bk_exit_walk w (ha i) hxB
    exact ⟨y, Finset.mem_sdiff.mpr ⟨mem_bkBox.mpr hy1, fun h ↦ hy2 (mem_bkBox.mp h)⟩, hr⟩
  rcases card_add_two_le_of_isBranchPoint S.card _ Y S le_rfl hbr with h | h
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · omega

/-- **Trifurcations have probability zero.** At every density, by translation invariance and the
deterministic count. -/
theorem bondMeasure_bkTrif_eq_zero (p : unitInterval) :
    gridGraphZ2.bondMeasure p (bkTrif (0, 0)) = 0 := by
  classical
  set μ := gridGraphZ2.bondMeasure p
  have hsum : ∀ n : ℕ, (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * μ (bkTrif (0, 0)) ≤ ((8 * n + 8 : ℕ) : ℝ≥0∞) := by
    intro n
    calc (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * μ (bkTrif (0, 0))
        = ∑ v ∈ bkBox n, μ (bkTrif v) := by
          rw [Finset.sum_congr rfl fun v _ ↦ bondMeasure_bkTrif_eq p v, Finset.sum_const,
            card_bkBox, nsmul_eq_mul]
      _ = ∑ v ∈ bkBox n, ∫⁻ ω, (bkTrif v).indicator 1 ω ∂μ := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [lintegral_indicator_one (measurableSet_bkTrif v)]
      _ = ∫⁻ ω, ∑ v ∈ bkBox n, (bkTrif v).indicator 1 ω ∂μ :=
          (lintegral_finsetSum _ fun v _ ↦ measurable_one.indicator (measurableSet_bkTrif v)).symm
      _ ≤ ∫⁻ _, ((8 * n + 8 : ℕ) : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          simp only [Set.indicator_apply, Pi.one_apply]
          rw [Finset.sum_boole]
          exact_mod_cast card_filter_bkTrif_le ω n
      _ = ((8 * n + 8 : ℕ) : ℝ≥0∞) := by
          rw [lintegral_const, measure_univ, mul_one]
  by_contra hne
  have hpos : 0 < μ (bkTrif (0, 0)) := pos_iff_ne_zero.mpr hne
  have hfin : μ (bkTrif (0, 0)) ≠ ⊤ := measure_ne_top _ _
  set c := (μ (bkTrif (0, 0))).toReal
  have hc : 0 < c := ENNReal.toReal_pos hne hfin
  have hreal : ∀ n : ℕ, ((2 * n + 1 : ℝ)) ^ 2 * c ≤ 8 * n + 8 := by
    intro n
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (hsum n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
    push_cast at h
    exact h
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / c)
  have h1 := hreal n
  have h8 : 8 < (n : ℝ) * c := by rwa [div_lt_iff₀ hc] at hn
  nlinarith

/-! ### Finite energy for an arbitrary prescription on finitely many bonds -/

open Classical in
/-- The configuration equal to `ξ` on `F` and to `ω` elsewhere. -/
noncomputable def bkConfigSet {ι : Type*} (F : Set ι) (ξ ω : ι → Bool) : ι → Bool :=
  fun e ↦ if e ∈ F then ξ e else ω e

theorem bkConfigSet_of_mem {ι : Type*} {F : Set ι} {ξ ω : ι → Bool} {e : ι} (he : e ∈ F) :
    bkConfigSet F ξ ω e = ξ e := by
  simp [bkConfigSet, he]

theorem bkConfigSet_of_notMem {ι : Type*} {F : Set ι} {ξ ω : ι → Bool} {e : ι} (he : e ∉ F) :
    bkConfigSet F ξ ω e = ω e := by
  simp [bkConfigSet, he]

theorem bkConfigSet_empty {ι : Type*} (ξ : ι → Bool) : bkConfigSet (∅ : Set ι) ξ = id := by
  funext ω e
  simp [bkConfigSet]

theorem bkConfigSet_insert {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι) (ξ ω : ι → Bool) :
    bkConfigSet ((insert a s : Finset ι) : Set ι) ξ ω =
      setCoord (bkConfigSet (s : Set ι) ξ ω) a (ξ a) := by
  funext e
  by_cases hea : e = a
  · rw [hea, setCoord_same,
      bkConfigSet_of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self a s))]
  · rw [setCoord_of_ne _ _ hea]
    by_cases hes : e ∈ s
    · rw [bkConfigSet_of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hes)),
        bkConfigSet_of_mem (Finset.mem_coe.mpr hes)]
    · have hins : e ∉ ((insert a s : Finset ι) : Set ι) := by
        rw [Finset.mem_coe, Finset.mem_insert]
        exact fun h ↦ h.elim hea hes
      rw [bkConfigSet_of_notMem hins, bkConfigSet_of_notMem (mt Finset.mem_coe.mp hes)]

theorem measurable_bkConfigSet {ι : Type*} (F : Set ι) (ξ : ι → Bool) :
    Measurable (bkConfigSet F ξ) := by
  refine Measurable.of_eval fun e ↦ ?_
  by_cases he : e ∈ F
  · simp only [bkConfigSet, he, ↓reduceIte]
    exact measurable_const
  · simp only [bkConfigSet, he, ↓reduceIte]
    exact measurable_pi_apply e

theorem measurableSet_comap_singleton_eval_bk {ι : Type*} (i : ι) (b : Bool) :
    MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = b} :=
  ⟨(fun η : ({i} : Set ι) → Bool ↦ η ⟨i, rfl⟩) ⁻¹' {b},
    (measurableSet_singleton b).preimage (measurable_pi_apply _), rfl⟩

/-- **Single-coordinate finite energy, either value.** If `q ≤ p` and `q ≤ 1 - p`, then
`q · P(setCoord ω i b ∈ B) ≤ P(B)`. -/
theorem mul_measureReal_setCoord_le_bk {ι : Type*} (p : unitInterval) {q : ℝ} (hq : q ≤ p)
    (hq' : q ≤ 1 - p) {B : Set (ι → Bool)} (hB : MeasurableSet B) (i : ι) (b : Bool) :
    q * (bernoulliHomMeasure ι p).real {ω | setCoord ω i b ∈ B} ≤
      (bernoulliHomMeasure ι p).real B := by
  set μ := bernoulliHomMeasure ι p
  have hind : IndepSet {ω : ι → Bool | setCoord ω i b ∈ B} {ω | ω i = b} μ :=
    (indep_comap_domRestrict_bernoulliProdMeasure (fun _ : ι ↦ p)
      (disjoint_compl_left : Disjoint ({i}ᶜ : Set ι) {i})).indepSet_of_measurableSet
      (measurable_comap_compl_setCoord_bk i b hB) (measurableSet_comap_singleton_eval_bk i b)
  have hsub : {ω : ι → Bool | setCoord ω i b ∈ B} ∩ {ω | ω i = b} ⊆ B := by
    rintro ω ⟨hω, hωi⟩
    have hωi' : ω i = b := hωi
    have hfix : setCoord ω i b = ω := by rw [← hωi', setCoord_self]
    rw [← hfix]
    exact hω
  have hb : q ≤ μ.real {ω | ω i = b} := by
    cases b
    · rw [show μ = bernoulliProdMeasure (fun _ : ι ↦ p) from rfl,
        bernoulliProdMeasure_real_eval_false]
      exact hq'
    · rw [show μ = bernoulliProdMeasure (fun _ : ι ↦ p) from rfl,
        bernoulliProdMeasure_real_eval_true]
      exact hq
  have heq : μ.real ({ω : ι → Bool | setCoord ω i b ∈ B} ∩ {ω | ω i = b}) =
      μ.real {ω | ω i = b} * μ.real {ω : ι → Bool | setCoord ω i b ∈ B} := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, mul_comm]
  calc q * μ.real {ω | setCoord ω i b ∈ B}
      ≤ μ.real {ω | ω i = b} * μ.real {ω | setCoord ω i b ∈ B} :=
        mul_le_mul_of_nonneg_right hb measureReal_nonneg
    _ = _ := heq.symm
    _ ≤ μ.real B := measureReal_mono hsub

/-- **Finite energy.** Prescribing finitely many coordinates costs at most a factor `q ^ |s|`. -/
theorem pow_card_mul_measureReal_bkConfigSet_le {ι : Type*} (p : unitInterval) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ p) (hq' : q ≤ 1 - p) (s : Finset ι) (ξ : ι → Bool)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    q ^ s.card * (bernoulliHomMeasure ι p).real (bkConfigSet (s : Set ι) ξ ⁻¹' B) ≤
      (bernoulliHomMeasure ι p).real B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul, Finset.coe_empty, bkConfigSet_empty,
      Set.preimage_id]
  | insert a s ha ih =>
    have hB' : MeasurableSet {η : ι → Bool | setCoord η a (ξ a) ∈ B} :=
      measurable_setCoord a (ξ a) hB
    have hpre : bkConfigSet ((insert a s : Finset ι) : Set ι) ξ ⁻¹' B =
        bkConfigSet (s : Set ι) ξ ⁻¹' {η | setCoord η a (ξ a) ∈ B} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, bkConfigSet_insert]
    have h1 := ih (B := {η : ι → Bool | setCoord η a (ξ a) ∈ B}) hB'
    have h2 := mul_measureReal_setCoord_le_bk p hq hq' hB a (ξ a)
    rw [Finset.card_insert_of_notMem ha, hpre, pow_succ]
    calc q ^ s.card * q * (bernoulliHomMeasure ι p).real
          (bkConfigSet (s : Set ι) ξ ⁻¹' {η | setCoord η a (ξ a) ∈ B})
        = q * (q ^ s.card * (bernoulliHomMeasure ι p).real
            (bkConfigSet (s : Set ι) ξ ⁻¹' {η | setCoord η a (ξ a) ∈ B})) := by ring
      _ ≤ q * (bernoulliHomMeasure ι p).real {η | setCoord η a (ξ a) ∈ B} :=
          mul_le_mul_of_nonneg_left h1 hq0
      _ ≤ (bernoulliHomMeasure ι p).real B := h2

/-! ### Walk lemmas -/

section Walks

variable {V : Type*} {G : SimpleGraph V}

/-- **First hit.** A walk from outside `S` to a vertex of `S` has a first vertex `w ∈ S`; the part
before it avoids `S`. -/
theorem bk_walk_first_hit {S : Set V} : ∀ {x y : V} (W : G.Walk x y), x ∉ S → y ∈ S →
    ∃ a w, w ∈ S ∧ G.Adj a w ∧ s(a, w) ∈ W.edges ∧ ∃ R : G.Walk x a,
      (∀ z ∈ R.support, z ∉ S) ∧ (∀ z ∈ R.support, z ∈ W.support) ∧
        ∀ e ∈ R.edges, e ∈ W.edges := by
  intro x y W
  induction W with
  | nil => exact fun hx hy ↦ absurd hy hx
  | @cons x z y h W ih =>
    intro hx hy
    by_cases hz : z ∈ S
    · refine ⟨x, z, hz, h, by simp, Walk.nil, ?_, ?_, ?_⟩
      · intro v hv
        rw [Walk.support_nil, List.mem_singleton] at hv
        rw [hv]; exact hx
      · intro v hv
        rw [Walk.support_nil, List.mem_singleton] at hv
        rw [hv]; exact Walk.start_mem_support _
      · intro e he
        simp at he
    · obtain ⟨a, w, hw, haw, hedge, R, hRS, hRW, hRE⟩ := ih hz hy
      refine ⟨a, w, hw, haw, by simp [hedge], Walk.cons h R, ?_, ?_, ?_⟩
      · intro v hv
        rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hx
        · exact hRS v hv
      · intro v hv
        rw [Walk.support_cons, List.mem_cons] at hv
        rw [Walk.support_cons, List.mem_cons]
        rcases hv with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr (hRW v hv)
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rw [Walk.edges_cons, List.mem_cons]
        rcases he with rfl | he
        · exact Or.inl rfl
        · exact Or.inr (hRE e he)

/-- The first step of a path that is not a single vertex. -/
theorem bk_path_first_step {x y : V} (P : G.Walk x y) (hP : P.IsPath) (hxy : x ≠ y) :
    ∃ a, G.Adj x a ∧ s(x, a) ∈ P.edges ∧ ∃ R : G.Walk a y,
      (∀ z ∈ R.support, z ∈ P.support ∧ z ≠ x) ∧ ∀ e ∈ R.edges, e ∈ P.edges := by
  cases P with
  | nil => exact absurd rfl hxy
  | @cons _ a _ h R =>
    rw [Walk.cons_isPath_iff] at hP
    refine ⟨a, h, by simp, R, fun z hz ↦ ⟨by simp [hz], fun h ↦ hP.2 (h ▸ hz)⟩, fun e he ↦ ?_⟩
    rw [Walk.edges_cons, List.mem_cons]
    exact Or.inr he

/-- **Splitting a path at an interior vertex.** -/
theorem bk_path_split : ∀ {x y : V} (P : G.Walk x y), P.IsPath → ∀ w ∈ P.support, w ≠ x →
    w ≠ y → ∃ a₁ a₂, G.Adj w a₁ ∧ G.Adj w a₂ ∧ s(w, a₁) ∈ P.edges ∧ s(w, a₂) ∈ P.edges ∧
      ∃ (R₁ : G.Walk a₁ x) (R₂ : G.Walk a₂ y),
        (∀ z ∈ R₁.support, z ∈ P.support ∧ z ≠ w) ∧ (∀ z ∈ R₂.support, z ∈ P.support ∧ z ≠ w) ∧
        (∀ z ∈ R₁.support, z ∉ R₂.support) ∧ (∀ e ∈ R₁.edges, e ∈ P.edges) ∧
        ∀ e ∈ R₂.edges, e ∈ P.edges := by
  intro x y P
  induction P with
  | nil =>
    intro _ w hw hwx _
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hwx
  | @cons x z y h P ih =>
    intro hP w hw hwx hwy
    rw [Walk.cons_isPath_iff] at hP
    obtain ⟨hP', hxP⟩ := hP
    have hwP : w ∈ P.support := by
      rw [Walk.support_cons, List.mem_cons] at hw
      exact hw.resolve_left hwx
    by_cases hzw : z = w
    · subst hzw
      obtain ⟨a₂, hadj₂, hedge₂, R₂, hR₂, hR₂E⟩ := bk_path_first_step P hP' hwy
      refine ⟨x, a₂, h.symm, hadj₂, by simp [Sym2.eq_swap], by simp [hedge₂], Walk.nil, R₂,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [Walk.support_nil, List.mem_singleton] at hv
        subst hv
        exact ⟨Walk.start_mem_support _, fun h ↦ hxP (h ▸ Walk.start_mem_support P)⟩
      · intro v hv
        exact ⟨by simp [(hR₂ v hv).1], (hR₂ v hv).2⟩
      · intro v hv hv2
        rw [Walk.support_nil, List.mem_singleton] at hv
        subst hv
        exact hxP (hR₂ _ hv2).1
      · intro e he; simp at he
      · intro e he; simp [hR₂E e he]
    · obtain ⟨a₁, a₂, h₁, h₂, he₁, he₂, R₁, R₂, hR₁, hR₂, hdisj, hE₁, hE₂⟩ :=
        ih hP' w hwP (Ne.symm hzw) hwy
      refine ⟨a₁, a₂, h₁, h₂, by simp [he₁], by simp [he₂], R₁.concat h.symm, R₂, ?_, ?_, ?_, ?_,
        ?_⟩
      · intro v hv
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact ⟨by simp [(hR₁ v hv).1], (hR₁ v hv).2⟩
        · exact ⟨Walk.start_mem_support _, Ne.symm hwx⟩
      · intro v hv
        exact ⟨by simp [(hR₂ v hv).1], (hR₂ v hv).2⟩
      · intro v hv hv2
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hdisj v hv hv2
        · exact hxP (hR₂ _ hv2).1
      · intro e he
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · simp [hE₁ e he]
        · simp [Sym2.eq_swap]
      · intro e he; simp [hE₂ e he]

/-- Walks in a restricted graph stay in the restricting set. -/
theorem bk_support_subset_of_restrict {W : Set V} :
    ∀ {x y : V} (R : (bkRestrict G W).Walk x y), x ∈ W → ∀ z ∈ R.support, z ∈ W := by
  intro x y R
  induction R with
  | nil =>
    intro hx z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]; exact hx
  | cons h R ih =>
    intro hx z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih h.2.2 z hz

end Walks

/-! ### Local modification: creating a trifurcation -/

/-- Bonds with at least one endpoint in the box `[-m, m]²`. -/
def bkInside (m : ℕ) : Set gridGraphZ2.edgeSet :=
  {e | ∃ x ∈ (e : Sym2 (ℤ × ℤ)), x ∈ squareBox m}

theorem mem_squareBox_succ_of_mem {m : ℕ} {x : ℤ × ℤ} (hx : x ∈ squareBox m) :
    x ∈ squareBox (m + 1) :=
  ⟨by have := hx.1; omega, by have := hx.2; omega⟩

theorem bkInside_finite (m : ℕ) : (bkInside m).Finite := by
  refine (squareBoxEdges_finite (m + 1)).subset ?_
  rintro ⟨z, hz⟩ ⟨x, hx, hxB⟩
  induction z using Sym2.ind with
  | _ a b =>
  have hab : gridGraphZ2.Adj a b := gridGraphZ2.mem_edgeSet.mp hz
  show ∀ y ∈ s(a, b), y ∈ squareBox (m + 1)
  intro y hy
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact mem_squareBox_succ_of_mem hxB
  · exact mem_squareBox_succ_of_adj hxB hab
  · exact mem_squareBox_succ_of_adj hxB hab.symm
  · exact mem_squareBox_succ_of_mem hxB

theorem mem_bkInside_iff {m : ℕ} {x y : ℤ × ℤ} (h : s(x, y) ∈ gridGraphZ2.edgeSet) :
    (⟨s(x, y), h⟩ : gridGraphZ2.edgeSet) ∈ bkInside m ↔ x ∈ squareBox m ∨ y ∈ squareBox m := by
  constructor
  · rintro ⟨z, hz, hzB⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Or.inl hzB
    · exact Or.inr hzB
  · rintro (hx | hy)
    · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
    · exact ⟨y, Sym2.mem_mk_right x y, hy⟩

open Classical in
/-- The bond prescription opening exactly the bonds of `E`. -/
noncomputable def bkOpenOnly (E : Set (Sym2 (ℤ × ℤ))) : HarrisConfig :=
  fun e ↦ decide ((e : Sym2 (ℤ × ℤ)) ∈ E)

open Classical in
theorem bk_modified_adj_in {m : ℕ} {E : Set (Sym2 (ℤ × ℤ))} {ω : HarrisConfig} {x y : ℤ × ℤ}
    (hin : x ∈ squareBox m ∨ y ∈ squareBox m) :
    (gridGraphZ2.bondOpenGraph (bkConfigSet (bkInside m) (bkOpenOnly E) ω)).Adj x y ↔
      gridGraphZ2.Adj x y ∧ s(x, y) ∈ E := by
  rw [SimpleGraph.bondOpenGraph_adj]
  constructor
  · rintro ⟨h, hω⟩
    rw [bkConfigSet_of_mem ((mem_bkInside_iff _).mpr hin)] at hω
    exact ⟨h, of_decide_eq_true hω⟩
  · rintro ⟨h, hE⟩
    refine ⟨h, ?_⟩
    rw [bkConfigSet_of_mem ((mem_bkInside_iff _).mpr hin)]
    exact decide_eq_true hE

theorem bk_modified_adj_out {m : ℕ} {E : Set (Sym2 (ℤ × ℤ))} {ω : HarrisConfig} {x y : ℤ × ℤ}
    (hx : x ∉ squareBox m) (hy : y ∉ squareBox m) :
    (gridGraphZ2.bondOpenGraph (bkConfigSet (bkInside m) (bkOpenOnly E) ω)).Adj x y ↔
      (gridGraphZ2.bondOpenGraph ω).Adj x y := by
  rw [SimpleGraph.bondOpenGraph_adj, SimpleGraph.bondOpenGraph_adj]
  have hout : ∀ h : gridGraphZ2.Adj x y,
      (⟨s(x, y), gridGraphZ2.mem_edgeSet.mpr h⟩ : gridGraphZ2.edgeSet) ∉ bkInside m :=
    fun h hin ↦ ((mem_bkInside_iff _).mp hin).elim hx hy
  constructor
  · rintro ⟨h, hω⟩
    rw [bkConfigSet_of_notMem (hout h)] at hω
    exact ⟨h, hω⟩
  · rintro ⟨h, hω⟩
    exact ⟨h, by rw [bkConfigSet_of_notMem (hout h)]; exact hω⟩

theorem harrisExtOpen_le (m : ℕ) (ω : HarrisConfig) :
    harrisExtOpen m ω ≤ gridGraphZ2.bondOpenGraph ω :=
  fun x y h ↦ ((harrisExtOpen_adj m ω x y).mp h).1

theorem not_mem_of_harrisExtOpen_reachable {m : ℕ} {ω : HarrisConfig} {x y : ℤ × ℤ}
    (h : (harrisExtOpen m ω).Reachable x y) (hx : x ∉ squareBox m) : y ∉ squareBox m := by
  obtain ⟨W⟩ := h.symm
  cases W with
  | nil => exact hx
  | cons hadj _ => exact ((harrisExtOpen_adj m ω _ _).mp hadj).2.1

/-- **A tripod makes a trifurcation.** Suppose `u 0, u 1, u 2` lie outside `[-m, m]²` in three
infinite exterior clusters of `ω` that are pairwise disjoint, and that inside the box there are
three branches `T i` from neighbours `a i` of `w` to `u i`, pairwise disjoint and avoiding `w`. If
exactly the branch bonds and the bonds `w — a i` are opened among the bonds touching the box,
`w` is a trifurcation. -/
theorem bk_isTrifurcation_of_tripod {m : ℕ} {ω : HarrisConfig} {u a : Fin 3 → ℤ × ℤ}
    {w : ℤ × ℤ} {T : Fin 3 → Set (ℤ × ℤ)} {D : Fin 3 → Set (Sym2 (ℤ × ℤ))}
    (hw : w ∈ squareBox m) (hu : ∀ i, u i ∉ squareBox m)
    (hext : ∀ i, ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) (u i)).Infinite)
    (hextsep : ∀ i j, i ≠ j → ¬ (harrisExtOpen m ω).Reachable (u i) (u j))
    (hadj : ∀ i, gridGraphZ2.Adj w (a i)) (haT : ∀ i, a i ∈ T i)
    (hTbox : ∀ i, ∀ x ∈ T i, x ∈ squareBox m ∨ x = u i) (hwT : ∀ i, w ∉ T i)
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ T i, x ∉ T j) (hDT : ∀ i, ∀ e ∈ D i, ∀ x ∈ e, x ∈ T i)
    (hwalk : ∀ i, ∃ W : gridGraphZ2.Walk (a i) (u i), ∀ e ∈ W.edges, e ∈ D i) :
    bkConfigSet (bkInside m)
      (bkOpenOnly {e | (∃ i, e = s(w, a i)) ∨ ∃ i, e ∈ D i}) ω ∈ bkTrif w := by
  set E : Set (Sym2 (ℤ × ℤ)) := {e | (∃ i, e = s(w, a i)) ∨ ∃ i, e ∈ D i}
  set ω' := bkConfigSet (bkInside m) (bkOpenOnly E) ω
  set G' := gridGraphZ2.bondOpenGraph ω'
  let X : Fin 3 → Set (ℤ × ℤ) := fun i ↦ T i ∪ {x | (harrisExtOpen m ω).Reachable (u i) x}
  have hextout : ∀ i x, (harrisExtOpen m ω).Reachable (u i) x → x ∉ squareBox m :=
    fun i _ hx ↦ not_mem_of_harrisExtOpen_reachable hx (hu i)
  have hext_le : harrisExtOpen m ω ≤ bkAvoid G' w := by
    intro x y h
    obtain ⟨hopen, hx, hy⟩ := (harrisExtOpen_adj m ω x y).mp h
    exact ⟨(bk_modified_adj_out hx hy).mpr hopen, fun h ↦ hx (h ▸ hw), fun h ↦ hy (h ▸ hw)⟩
  -- the branch walks are open and avoid `w`
  have hlift : ∀ i, ∀ {x y : ℤ × ℤ} (W : gridGraphZ2.Walk x y), x ∈ T i →
      (∀ e ∈ W.edges, e ∈ D i) → (bkAvoid G' w).Reachable x y := by
    intro i x y W
    induction W with
    | nil => exact fun _ _ ↦ Reachable.refl _
    | @cons x z y h W ih =>
      intro hx hE
      have hedge : s(x, z) ∈ D i := hE _ (by simp)
      have hz : z ∈ T i := hDT i _ hedge z (Sym2.mem_mk_right x z)
      have hin : x ∈ squareBox m ∨ z ∈ squareBox m := by
        rcases hTbox i x hx with hxB | hxu
        · exact Or.inl hxB
        · rcases hTbox i z hz with hzB | hzu
          · exact Or.inr hzB
          · exact absurd (hxu.trans hzu.symm) (gridGraphZ2.ne_of_adj h)
      have hadj' : (bkAvoid G' w).Adj x z :=
        ⟨(bk_modified_adj_in hin).mpr ⟨h, Or.inr ⟨i, hedge⟩⟩,
          fun h ↦ hwT i (h ▸ hx), fun h ↦ hwT i (h ▸ hz)⟩
      exact hadj'.reachable.trans (ih hz fun e he ↦ hE e (by simp [he]))
  refine isTrifurcation_of_sets a X (fun i ↦ (bk_modified_adj_in (Or.inl hw)).mpr
    ⟨hadj i, Or.inl ⟨i, rfl⟩⟩) (fun i ↦ Or.inl (haT i)) ?_ ?_ ?_
  · intro i x y hx hyw hxy
    by_cases hin : x ∈ squareBox m ∨ y ∈ squareBox m
    · obtain ⟨_, hE⟩ := (bk_modified_adj_in hin).mp hxy
      rcases hE with ⟨j, hj⟩ | ⟨j, hj⟩
      · rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · rcases hx with hx | hx
          · exact absurd hx (hwT i)
          · exact absurd hw (hextout i _ hx)
        · exact absurd rfl hyw
      · have hxj : x ∈ T j := hDT j _ hj x (Sym2.mem_mk_left x y)
        have hyj : y ∈ T j := hDT j _ hj y (Sym2.mem_mk_right x y)
        by_cases hij : i = j
        · subst hij; exact Or.inl hyj
        · rcases hx with hx | hx
          · exact absurd hxj (hdisj i j hij x hx)
          · rcases hTbox j x hxj with hxB | hxu
            · exact absurd hxB (hextout i x hx)
            · exact absurd (hxu ▸ hx) (hextsep i j hij)
    · push Not at hin
      obtain ⟨hxB, hyB⟩ := hin
      have hopen : (gridGraphZ2.bondOpenGraph ω).Adj x y := (bk_modified_adj_out hxB hyB).mp hxy
      have hextadj : (harrisExtOpen m ω).Adj x y := (harrisExtOpen_adj m ω x y).mpr ⟨hopen, hxB, hyB⟩
      have hxext : (harrisExtOpen m ω).Reachable (u i) x := by
        rcases hx with hx | hx
        · rcases hTbox i x hx with hxB' | hxu
          · exact absurd hxB' hxB
          · rw [hxu]
        · exact hx
      exact Or.inr (hxext.trans hextadj.reachable)
  · intro i j hij hx
    rcases hx with hx | hx
    · exact hdisj j i (Ne.symm hij) (a j) (haT j) hx
    · rcases hTbox j (a j) (haT j) with hB | hu
      · exact hextout i _ hx hB
      · exact hextsep i j hij (hu ▸ hx)
  · intro i
    obtain ⟨W, hWE⟩ := hwalk i
    have hau : (bkAvoid G' w).Reachable (a i) (u i) := hlift i W (haT i) hWE
    refine Set.Infinite.mono ?_ (hext i)
    intro x hx
    exact hau.trans ((show (harrisExtOpen m ω).Reachable (u i) x from hx).mono hext_le)

/-! ### Building the tripod inside the box -/

/-- The box `[-m, m]²` is connected inside itself, by a path. -/
theorem bk_box_path {m : ℕ} {x y : ℤ × ℤ} (hx : x ∈ squareBox m) (hy : y ∈ squareBox m) :
    ∃ W : gridGraphZ2.Walk x y, W.IsPath ∧ ∀ z ∈ W.support, z ∈ squareBox m := by
  have hle : gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges m) (fun _ ↦ false)) ≤
      bkRestrict gridGraphZ2 (squareBox m) := by
    intro a b hab
    obtain ⟨h, hω⟩ := hab
    have hmem : (⟨s(a, b), gridGraphZ2.mem_edgeSet.mpr h⟩ : gridGraphZ2.edgeSet) ∈
        squareBoxEdges m := by
      by_contra hnot
      rw [configOpenOn_of_notMem hnot] at hω
      exact Bool.false_ne_true hω
    exact ⟨h, hmem a (Sym2.mem_mk_left a b), hmem b (Sym2.mem_mk_right a b)⟩
  obtain ⟨R⟩ := (reachable_configOpenOn_squareBoxEdges (ω := fun _ ↦ false) hx hy).mono hle
  refine ⟨(R.toPath : (bkRestrict gridGraphZ2 (squareBox m)).Walk x y).mapLe
    (bkRestrict_le _ _), (R.toPath.2).mapLe _, fun z hz ↦ ?_⟩
  rw [Walk.support_mapLe_eq_support] at hz
  exact bk_support_subset_of_restrict _ hx z hz

/-- **Existence of a tripod.** For three distinct vertices `u i` outside `[-m, m]²`, each adjacent
to a box vertex, there is a box vertex `w` with three disjoint branches to them. -/
theorem bk_exists_tripod {m : ℕ} {u : Fin 3 → ℤ × ℤ} (hu : ∀ i, u i ∉ squareBox m)
    (hb : ∀ i, ∃ b ∈ squareBox m, gridGraphZ2.Adj b (u i)) (hne : ∀ i j, i ≠ j → u i ≠ u j) :
    ∃ w ∈ squareBox m, ∃ (a : Fin 3 → ℤ × ℤ) (T : Fin 3 → Set (ℤ × ℤ))
      (D : Fin 3 → Set (Sym2 (ℤ × ℤ))),
      (∀ i, gridGraphZ2.Adj w (a i)) ∧ (∀ i, a i ∈ T i) ∧
      (∀ i, ∀ x ∈ T i, x ∈ squareBox m ∨ x = u i) ∧ (∀ i, w ∉ T i) ∧
      (∀ i j, i ≠ j → ∀ x ∈ T i, x ∉ T j) ∧ (∀ i, ∀ e ∈ D i, ∀ x ∈ e, x ∈ T i) ∧
      ∀ i, ∃ W : gridGraphZ2.Walk (a i) (u i), ∀ e ∈ W.edges, e ∈ D i := by
  obtain ⟨b₀, hb₀, hu₀⟩ := hb 0
  obtain ⟨b₁, hb₁, hu₁⟩ := hb 1
  obtain ⟨b₂, hb₂, hu₂⟩ := hb 2
  have h01 : u 0 ≠ u 1 := hne 0 1 (by decide)
  have h02 : u 0 ≠ u 2 := hne 0 2 (by decide)
  have h12 : u 1 ≠ u 2 := hne 1 2 (by decide)
  -- the path `P` from `u 0` to `u 1` through the box
  obtain ⟨P₀, hP₀, hP₀B⟩ := bk_box_path hb₀ hb₁
  let P : gridGraphZ2.Walk (u 0) (u 1) := Walk.cons hu₀.symm (P₀.concat hu₁)
  have hPsupp : ∀ z ∈ P.support, z = u 0 ∨ z ∈ squareBox m ∨ z = u 1 := by
    intro z hz
    simp only [P, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hP₀B z hz))
    · exact Or.inr (Or.inr rfl)
  have hPpath : P.IsPath := by
    refine (Walk.cons_isPath_iff _ _).mpr ⟨hP₀.concat (fun h ↦ hu 1 (hP₀B _ h)) hu₁, ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hu 0 (hP₀B _ h)
    · exact h01 h
  -- the walk `Q` from `u 2` to `b₀ ∈ P`
  obtain ⟨Q₀, -, hQ₀B⟩ := bk_box_path hb₂ hb₀
  let Q : gridGraphZ2.Walk (u 2) b₀ := Walk.cons hu₂.symm Q₀
  have hQsupp : ∀ z ∈ Q.support, z = u 2 ∨ z ∈ squareBox m := by
    intro z hz
    simp only [Q, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (hQ₀B z hz)
  have hu2P : u 2 ∉ P.support := by
    intro h
    rcases hPsupp _ h with h | h | h
    · exact h02 h.symm
    · exact hu 2 h
    · exact h12 h.symm
  have hb0P : b₀ ∈ P.support := by
    simp only [P, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (Walk.start_mem_support _))
  obtain ⟨a₂, w, hwP, ha₂w, hedge₂, R, hRP, hRQ, -⟩ :=
    bk_walk_first_hit (S := {z | z ∈ P.support}) Q hu2P hb0P
  have hwP' : w ∈ P.support := hwP
  have hwB : w ∈ squareBox m := by
    rcases hQsupp w (Walk.snd_mem_support_of_mem_edges _ hedge₂) with h | h
    · exact absurd (h ▸ hwP') hu2P
    · exact h
  obtain ⟨a₀, a₁, h₀, h₁, -, -, R₀, R₁, hR₀, hR₁, hdisj01, -, -⟩ :=
    bk_path_split P hPpath w hwP' (fun h ↦ hu 0 (h ▸ hwB)) (fun h ↦ hu 1 (h ▸ hwB))
  have hRsupp : ∀ z ∈ R.support, z ∉ P.support := fun z hz ↦ hRP z hz
  refine ⟨w, hwB, ![a₀, a₁, a₂], ![{z | z ∈ R₀.support}, {z | z ∈ R₁.support},
    {z | z ∈ R.support}], ![{e | e ∈ R₀.edges}, {e | e ∈ R₁.edges}, {e | e ∈ R.edges}],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact h₀
    · exact h₁
    · exact ha₂w.symm
  · intro i; fin_cases i
    · exact Walk.start_mem_support R₀
    · exact Walk.start_mem_support R₁
    · exact Walk.end_mem_support R
  · intro i; fin_cases i
    · intro x hx
      rcases hPsupp x (hR₀ x hx).1 with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exact absurd (h ▸ Walk.end_mem_support R₁) (hdisj01 x hx)
    · intro x hx
      rcases hPsupp x (hR₁ x hx).1 with h | h | h
      · exact absurd (h ▸ Walk.end_mem_support R₀) (fun h' ↦ hdisj01 _ h' hx)
      · exact Or.inl h
      · exact Or.inr h
    · intro x hx
      rcases hQsupp x (hRQ x hx) with h | h
      · exact Or.inr h
      · exact Or.inl h
  · intro i; fin_cases i
    · exact fun h ↦ (hR₀ w h).2 rfl
    · exact fun h ↦ (hR₁ w h).2 rfl
    · exact fun h ↦ hRsupp w h hwP'
  · intro i j hij x hx hxj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hdisj01 x hx hxj
    · exact hRsupp x hxj (hR₀ x hx).1
    · exact hdisj01 x hxj hx
    · exact hij rfl
    · exact hRsupp x hxj (hR₁ x hx).1
    · exact hRsupp x hx (hR₀ x hxj).1
    · exact hRsupp x hx (hR₁ x hxj).1
    · exact hij rfl
  · intro i; fin_cases i
    · exact fun e he x hx ↦ Walk.mem_support_of_mem_edges he hx
    · exact fun e he x hx ↦ Walk.mem_support_of_mem_edges he hx
    · exact fun e he x hx ↦ Walk.mem_support_of_mem_edges he hx
  · intro i; fin_cases i
    · exact ⟨R₀, fun e he ↦ he⟩
    · exact ⟨R₁, fun e he ↦ he⟩
    · exact ⟨R.reverse, fun e he ↦ by simpa [Walk.edges_reverse] using he⟩

/-! ### Three infinite clusters give three exterior clusters of a box -/

/-- Three vertices `u i` outside `[-m, m]²`, each adjacent to the box, in three infinite and
pairwise distinct clusters of the bonds outside the box. -/
def bkOuter (m : ℕ) (u : Fin 3 → ℤ × ℤ) : Set HarrisConfig :=
  {ω | (∀ i, u i ∉ squareBox m ∧ ∃ b ∈ squareBox m, gridGraphZ2.Adj b (u i)) ∧
    (∀ i, ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) (u i)).Infinite) ∧
    ∀ i j, i ≠ j → ¬ (harrisExtOpen m ω).Reachable (u i) (u j)}

theorem measurableSet_bkOuter (m : ℕ) (u : Fin 3 → ℤ × ℤ) : MeasurableSet (bkOuter m u) := by
  have heq : bkOuter m u =
      {_ω | ∀ i, u i ∉ squareBox m ∧ ∃ b ∈ squareBox m, gridGraphZ2.Adj b (u i)} ∩
      ((⋂ i, harrisExtRestrict m ⁻¹' (harrisExtGraph m).bondInfClusterEvent (u i)) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
          harrisExtRestrict m ⁻¹' ((harrisExtGraph m).bondConnEvent (u i) (u j))ᶜ) := by
    ext ω
    simp only [bkOuter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, SimpleGraph.mem_bondInfClusterEvent, SimpleGraph.mem_bondConnEvent,
      harrisExtOpen]
  rw [heq]
  exact (MeasurableSet.const _).inter ((MeasurableSet.iInter fun i ↦
    ((harrisExtGraph m).measurableSet_bondInfClusterEvent (u i)).preimage
      (measurable_harrisExtRestrict m)).inter (MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          ((harrisExtGraph m).measurableSet_bondConnEvent (u i) (u j)).compl.preimage
            (measurable_harrisExtRestrict m)))

/-- An infinite open cluster meeting the box leaves it through an exit bond into an infinite
exterior cluster that belongs to the same open cluster. -/
theorem bk_exists_exit {m : ℕ} {ω : HarrisConfig} {v : ℤ × ℤ} (hv : v ∈ squareBox m)
    (hinf : (gridGraphZ2.bondCluster ω v).Infinite) :
    ∃ b u, b ∈ squareBox m ∧ u ∉ squareBox m ∧ gridGraphZ2.Adj b u ∧
      (gridGraphZ2.bondOpenGraph ω).Reachable v u ∧
      ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) u).Infinite := by
  by_contra hnone
  push Not at hnone
  let Q : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
    {q | q ∈ harrisOpenExits m ω ∧ (gridGraphZ2.bondOpenGraph ω).Reachable v q.2}
  have hQ : Q.Finite := (harrisOpenExits_finite m ω).subset fun q hq ↦ hq.1
  have hfin : ∀ q ∈ Q, ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) q.2).Finite := by
    intro q hq
    obtain ⟨⟨hq1, hq2, hqa⟩, hqr⟩ := hq
    exact hnone q.1 q.2 hq1 hq2 (gridGraphZ2.bondOpenGraph_le ω hqa) hqr
  have hsub : gridGraphZ2.bondCluster ω v \ squareBox m ⊆
      ⋃ q ∈ Q, (harrisExtGraph m).bondCluster (harrisExtRestrict m ω) q.2 := by
    rintro x ⟨hx, hxB⟩
    rw [SimpleGraph.mem_bondCluster] at hx
    obtain ⟨W⟩ := hx.symm
    obtain ⟨b, y, hb, hy, hby, hyx⟩ := harris_exists_exit_of_walk W hxB hv
    have hvy : (gridGraphZ2.bondOpenGraph ω).Reachable v y :=
      hx.trans (hyx.mono (harrisExtOpen_le m ω)).symm
    exact Set.mem_biUnion (show ((b, y) : (ℤ × ℤ) × (ℤ × ℤ)) ∈ Q from ⟨⟨hb, hy, hby⟩, hvy⟩) hyx
  exact Set.Infinite.mono hsub (hinf.sdiff (squareBox_finite m)) (hQ.biUnion hfin)

/-- **Three infinite clusters are seen by some box.** -/
theorem squareAtLeastInf_three_subset_iUnion_bkOuter :
    squareAtLeastInf 3 ⊆ ⋃ m : ℕ, ⋃ u : Fin 3 → ℤ × ℤ, bkOuter m u := by
  rintro ω ⟨v, hinf, hsep⟩
  set m := Finset.univ.sup fun i ↦ max (v i).1.natAbs (v i).2.natAbs
  have hvB : ∀ i, v i ∈ squareBox m := by
    intro i
    have hle : max (v i).1.natAbs (v i).2.natAbs ≤ m :=
      Finset.le_sup (f := fun i ↦ max (v i).1.natAbs (v i).2.natAbs) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  have hex : ∀ i, ∃ b u, b ∈ squareBox m ∧ u ∉ squareBox m ∧ gridGraphZ2.Adj b u ∧
      (gridGraphZ2.bondOpenGraph ω).Reachable (v i) u ∧
      ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) u).Infinite :=
    fun i ↦ bk_exists_exit (hvB i) (hinf i)
  choose b u hb hu hbu hvu hinfu using hex
  refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨u, fun i ↦ ⟨hu i, b i, hb i, hbu i⟩, hinfu,
    fun i j hij hr ↦ hsep i j hij ?_⟩⟩
  exact (hvu i).trans ((hr.mono (harrisExtOpen_le m ω)).trans (hvu j).symm)

/-- **Local modification.** If `bkOuter m u` is nonempty, a fixed prescription of the bonds touching
the box turns every configuration of `bkOuter m u` into one with a trifurcation. -/
theorem bk_exists_modification {m : ℕ} {u : Fin 3 → ℤ × ℤ} (hne : (bkOuter m u).Nonempty) :
    ∃ (w : ℤ × ℤ) (ξ : HarrisConfig),
      bkOuter m u ⊆ bkConfigSet (bkInside m) ξ ⁻¹' bkTrif w := by
  obtain ⟨ω₀, hlayer, -, hsep₀⟩ := hne
  have hdist : ∀ i j, i ≠ j → u i ≠ u j := fun i j hij h ↦ hsep₀ i j hij (h ▸ Reachable.refl _)
  obtain ⟨w, hw, a, T, D, hadj, haT, hTbox, hwT, hdisj, hDT, hwalk⟩ :=
    bk_exists_tripod (fun i ↦ (hlayer i).1) (fun i ↦ (hlayer i).2) hdist
  refine ⟨w, bkOpenOnly {e | (∃ i, e = s(w, a i)) ∨ ∃ i, e ∈ D i}, fun ω hω ↦ ?_⟩
  obtain ⟨_, hext, hsep⟩ := hω
  exact bk_isTrifurcation_of_tripod hw (fun i ↦ (hlayer i).1) hext hsep hadj haT hTbox hwT hdisj
    hDT hwalk

/-! ### Burton–Keane -/

/-- **No three infinite clusters.** For `0 < p < 1`, almost surely there are not three distinct
infinite open clusters. -/
theorem bondMeasure_squareAtLeastInf_three_eq_zero (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : gridGraphZ2.bondMeasure p (squareAtLeastInf 3) = 0 := by
  set μ := gridGraphZ2.bondMeasure p
  refine measure_mono_null squareAtLeastInf_three_subset_iUnion_bkOuter
    (measure_iUnion_null fun m ↦ measure_iUnion_null fun u ↦ ?_)
  by_contra hne
  obtain ⟨w, ξ, hsub⟩ := bk_exists_modification (nonempty_of_measure_ne_zero hne)
  have hfin := bkInside_finite m
  set q : ℝ := min (p : ℝ) (1 - p)
  have hq0 : 0 < q := lt_min hp0 (by linarith)
  have hfe := pow_card_mul_measureReal_bkConfigSet_le p hq0.le (min_le_left _ _)
    (min_le_right _ _) hfin.toFinset ξ (measurableSet_bkTrif w)
  rw [Set.Finite.coe_toFinset] at hfe
  have htrif : μ.real (bkTrif w) = 0 := by
    rw [measureReal_def, bondMeasure_bkTrif_eq p w, bondMeasure_bkTrif_eq_zero p,
      ENNReal.toReal_zero]
  have hmono : μ.real (bkOuter m u) ≤ μ.real (bkConfigSet (bkInside m) ξ ⁻¹' bkTrif w) :=
    measureReal_mono hsub
  have hpos : 0 < μ.real (bkOuter m u) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hqpow : 0 < q ^ hfin.toFinset.card := pow_pos hq0 _
  have : q ^ hfin.toFinset.card * μ.real (bkConfigSet (bkInside m) ξ ⁻¹' bkTrif w) ≤ 0 := by
    have h := hfe
    rw [show bernoulliHomMeasure gridGraphZ2.edgeSet p = μ from rfl, htrif] at h
    exact h
  nlinarith [mul_pos hqpow (lt_of_lt_of_le hpos hmono)]

/-- **Burton–Keane uniqueness on the square lattice.** For `0 < p < 1`, almost surely there are no
two distinct infinite open clusters. -/
theorem burtonKeane_square (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2) = 0 := by
  rcases squareAtLeastInf_two_real_eq_zero_or_forall_eq_one p hp0 with h | h
  · exact h
  · have h3 := h 3
    rw [measureReal_def, bondMeasure_squareAtLeastInf_three_eq_zero p hp0 hp1,
      ENNReal.toReal_zero] at h3
    exact absurd h3 zero_ne_one

/-! ### Dual uniqueness at `p = 1/2` and the remaining planar lemma -/

theorem unitInterval_symm_harrisHalf : unitInterval.symm harrisHalf = harrisHalf :=
  Subtype.ext (by rw [unitInterval.coe_symm_eq]; show (1 : ℝ) - 1 / 2 = 1 / 2; norm_num)

/-- **Uniqueness of the infinite dual cluster at `p = 1/2`.** The dual configuration of critical
bond percolation is again critical bond percolation (PaperLib's planar duality), so it almost
surely has no two distinct infinite open clusters. -/
theorem burtonKeane_dual_half :
    (gridGraphZ2.bondMeasure harrisHalf).real
      (planarDualConfigEquiv ⁻¹' squareAtLeastInf 2) = 0 := by
  rw [← map_measureReal_apply planarDualConfigEquiv.measurable (measurableSet_squareAtLeastInf 2),
    SimpleGraph.bondMeasure_def, map_planarDualConfigEquiv_bernoulliHomMeasure,
    unitInterval_symm_harrisHalf, ← SimpleGraph.bondMeasure_def]
  exact burtonKeane_square harrisHalf (by norm_num [harrisHalf]) (by norm_num [harrisHalf])

/-- **The remaining planar lemma for CP-17 (a deterministic statement, not proved here).** For the
box `[-n, n]²`: whenever the four exterior primal arms and the four exterior dual arms (in
PaperLib's dual coordinates, whose box is `[-n + 1/2, n + 1/2]²` in the plane) all occur, there
are two distinct infinite primal clusters or two distinct infinite dual clusters. This is the
topological step of Zhang's argument: a primal open path joining the left and right primal arms
separates the top and bottom dual arms. -/
def HarrisPlanarSeparation (n : ℕ) : Prop :=
  harrisJoint (harrisArm n) ⊆ squareAtLeastInf 2 ∪ planarDualConfigEquiv ⁻¹' squareAtLeastInf 2

/-- **CP-17 from the planar lemma.** With primal and dual uniqueness proved, the deterministic
planar separation on arbitrarily large boxes gives `θ(1/2) = 0` and `p_c = 1/2`. -/
theorem harrisKesten_of_harrisPlanarSeparation
    (hsep : ∃ᶠ n in Filter.atTop, HarrisPlanarSeparation n) (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  refine harrisKesten_of_harrisArm_exclusion (hsep.mono fun n hn ↦ ?_) x
  refine le_antisymm ?_ measureReal_nonneg
  calc (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n))
      ≤ (gridGraphZ2.bondMeasure harrisHalf).real
          (squareAtLeastInf 2 ∪ planarDualConfigEquiv ⁻¹' squareAtLeastInf 2) :=
        measureReal_mono hn
    _ ≤ (gridGraphZ2.bondMeasure harrisHalf).real (squareAtLeastInf 2) +
          (gridGraphZ2.bondMeasure harrisHalf).real
            (planarDualConfigEquiv ⁻¹' squareAtLeastInf 2) := measureReal_union_le _ _
    _ = 0 := by
        rw [burtonKeane_square harrisHalf (by norm_num [harrisHalf]) (by norm_num [harrisHalf]),
          burtonKeane_dual_half, add_zero]

end Coelestis.CriticalPhenomena
