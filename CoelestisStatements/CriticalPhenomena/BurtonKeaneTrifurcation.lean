import CoelestisStatements.CriticalPhenomena.HarrisArmBound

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

theorem bkAvoid_mono {G H : SimpleGraph V} (hle : G ≤ H) (t : V) : bkAvoid G t ≤ bkAvoid H t := by
  sorry

theorem bkRestrict_le (G : SimpleGraph V) (W : Set V) : bkRestrict G W ≤ G := by
  sorry

/-- In `bkAvoid G t` the vertex `t` is isolated. -/
theorem eq_of_bkAvoid_reachable {G : SimpleGraph V} {t x : V}
    (h : (bkAvoid G t).Reachable t x) : x = t := by
  sorry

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
  sorry

theorem bkPart_disjoint (G : SimpleGraph V) (t : V) (a : Fin 3 → V)
    (hsep : ∀ i j, i ≠ j → ¬ (bkAvoid G t).Reachable (a i) (a j))
    {k l : Option (Fin 3)} (hkl : k ≠ l) {x : V} (hk : x ∈ bkPart G t a k)
    (hl : x ∈ bkPart G t a l) : False := by
  sorry

theorem bkPart_cover (G : SimpleGraph V) (t : V) (a : Fin 3 → V) (x : V) :
    ∃ k, x ∈ bkPart G t a k := by
  sorry

open Classical in
/-- Walks avoiding a branch point `s` inside a part stay in the restricted graph until they reach
`t`. -/
theorem bk_lift_walk [DecidableEq V] {G : SimpleGraph V} {Y : Finset V} {t s : V} {a : Fin 3 → V}
    {k : Option (Fin 3)} (htY : t ∉ Y) (hst : s ≠ t) :
    ∀ {x y : V} (_ : (bkAvoid G s).Walk x y), x ∈ insert t (bkPart G t a k) → y ∈ Y →
      ∃ y' ∈ insert t (Y.filter (· ∈ bkPart G t a k)),
        (bkAvoid (bkRestrict G (insert t (bkPart G t a k))) s).Reachable x y' := by
  sorry

open Classical in
/-- A branch point inside a part is a branch point of the restricted graph. -/
theorem isBranchPoint_restrict [DecidableEq V] {G : SimpleGraph V} {Y : Finset V} {t s : V} {a : Fin 3 → V}
    {k : Option (Fin 3)} (htY : t ∉ Y) (hst : s ≠ t) (hsk : s ∈ bkPart G t a k)
    (hs : IsBranchPoint G Y s) :
    IsBranchPoint (bkRestrict G (insert t (bkPart G t a k)))
      (insert t (Y.filter (· ∈ bkPart G t a k))) s := by
  sorry

open Classical in
/-- **Branch-point counting.** If every vertex of the finite set `S` is a branch point of `G`
relative to `Y`, then `S` is empty or `|S| + 2 ≤ |Y|`. -/
theorem card_add_two_le_of_isBranchPoint [DecidableEq V] :
    ∀ (n : ℕ) (G : SimpleGraph V) (Y S : Finset V), S.card ≤ n →
      (∀ t ∈ S, IsBranchPoint G Y t) → S = ∅ ∨ S.card + 2 ≤ Y.card := by
  sorry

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
  sorry

theorem isTrifurcation_iso_iff {W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}
    (φ : H ≃g H') (v : V) : IsTrifurcation H' (φ v) ↔ IsTrifurcation H v := by
  sorry

/-- **A trifurcation from three closed sets.** If `X i` contains `a i`, avoids `v`, is closed under
adjacency except towards `v`, does not contain the other `a j`, and the cluster of `a i` after
removing `v` is infinite, then `v` is a trifurcation. -/
theorem isTrifurcation_of_sets {H : SimpleGraph V} {v : V} (a : Fin 3 → V) (X : Fin 3 → Set V)
    (hadj : ∀ i, H.Adj v (a i)) (hmem : ∀ i, a i ∈ X i)
    (hclosed : ∀ i x y, x ∈ X i → y ≠ v → H.Adj x y → y ∈ X i)
    (hout : ∀ i j, i ≠ j → a j ∉ X i)
    (hinf : ∀ i, {x | (bkAvoid H v).Reachable (a i) x}.Infinite) : IsTrifurcation H v := by
  sorry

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
  sorry

theorem bkAvoid_bondOpenGraph (v : ℤ × ℤ) (ω : HarrisConfig) :
    bkAvoid (gridGraphZ2.bondOpenGraph ω) v = gridGraphZ2.bondOpenGraph (bkCloseAt v ω) := by
  sorry

theorem measurableSet_bkTrif (v : ℤ × ℤ) : MeasurableSet (bkTrif v) := by
  sorry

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

theorem measurable_bkPull (φ : gridGraphZ2 ≃g gridGraphZ2) : Measurable (bkPull φ) := by
  sorry

theorem map_bkPull (φ : gridGraphZ2 ≃g gridGraphZ2) (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).map (bkPull φ) = gridGraphZ2.bondMeasure p := by
  sorry

theorem bkPull_open_adj (φ : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) (a b : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (bkPull φ ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj (φ a) (φ b) := by
  sorry

/-- The automorphism is an isomorphism between the open graphs of `bkPull φ ω` and `ω`. -/
def bkPullOpenIso (φ : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) :
    gridGraphZ2.bondOpenGraph (bkPull φ ω) ≃g gridGraphZ2.bondOpenGraph ω where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {a b} ↦ (bkPull_open_adj φ ω a b).symm

theorem bkPull_preimage_bkTrif (φ : gridGraphZ2 ≃g gridGraphZ2) (v : ℤ × ℤ) :
    bkPull φ ⁻¹' bkTrif v = bkTrif (φ v) := by
  sorry

/-- **Translation invariance.** Every vertex is a trifurcation with the same probability. -/
theorem bondMeasure_bkTrif_eq (p : unitInterval) (v : ℤ × ℤ) :
    gridGraphZ2.bondMeasure p (bkTrif v) = gridGraphZ2.bondMeasure p (bkTrif (0, 0)) := by
  sorry

/-! #### Counting trifurcations in a box -/

/-- The box `[-n, n]²` as a finset. -/
def bkBox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

theorem mem_bkBox {n : ℕ} {v : ℤ × ℤ} : v ∈ bkBox n ↔ v ∈ squareBox n := by
  sorry

theorem card_bkBox (n : ℕ) : (bkBox n).card = (2 * n + 1) ^ 2 := by
  sorry

theorem bkBox_subset_succ (n : ℕ) : bkBox n ⊆ bkBox (n + 1) := by
  sorry

theorem mem_squareBox_succ_of_adj {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ squareBox n)
    (hadj : gridGraphZ2.Adj x y) : y ∈ squareBox (n + 1) := by
  sorry

/-- **First exit.** A walk avoiding `v` from a vertex of `[-n-1, n+1]²` to a vertex outside
`[-n, n]²` reaches the layer `[-n-1, n+1]² \ [-n, n]²` inside `[-n-1, n+1]²`. -/
theorem bk_exit_walk {ω : HarrisConfig} {n : ℕ} {v : ℤ × ℤ} :
    ∀ {z x : ℤ × ℤ} (_ : (bkAvoid (gridGraphZ2.bondOpenGraph ω) v).Walk z x),
      z ∈ squareBox (n + 1) → x ∉ squareBox n → ∃ y, y ∈ squareBox (n + 1) ∧ y ∉ squareBox n ∧
        (bkAvoid (bkRestrict (gridGraphZ2.bondOpenGraph ω) (squareBox (n + 1))) v).Reachable z y := by
  sorry

open Classical in
/-- **Deterministic counting.** In every configuration the box `[-n, n]²` contains at most
`8n + 8` trifurcations. -/
theorem card_filter_bkTrif_le (ω : HarrisConfig) (n : ℕ) :
    ((bkBox n).filter (fun v ↦ ω ∈ bkTrif v)).card ≤ 8 * n + 8 := by
  sorry

/-- **Trifurcations have probability zero.** At every density, by translation invariance and the
deterministic count. -/
theorem bondMeasure_bkTrif_eq_zero (p : unitInterval) :
    gridGraphZ2.bondMeasure p (bkTrif (0, 0)) = 0 := by
  sorry

/-! ### Finite energy for an arbitrary prescription on finitely many bonds -/

open Classical in
/-- The configuration equal to `ξ` on `F` and to `ω` elsewhere. -/
noncomputable def bkConfigSet {ι : Type*} (F : Set ι) (ξ ω : ι → Bool) : ι → Bool :=
  fun e ↦ if e ∈ F then ξ e else ω e

theorem bkConfigSet_of_mem {ι : Type*} {F : Set ι} {ξ ω : ι → Bool} {e : ι} (he : e ∈ F) :
    bkConfigSet F ξ ω e = ξ e := by
  sorry

theorem bkConfigSet_of_notMem {ι : Type*} {F : Set ι} {ξ ω : ι → Bool} {e : ι} (he : e ∉ F) :
    bkConfigSet F ξ ω e = ω e := by
  sorry

theorem bkConfigSet_empty {ι : Type*} (ξ : ι → Bool) : bkConfigSet (∅ : Set ι) ξ = id := by
  sorry

theorem bkConfigSet_insert {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι) (ξ ω : ι → Bool) :
    bkConfigSet ((insert a s : Finset ι) : Set ι) ξ ω =
      setCoord (bkConfigSet (s : Set ι) ξ ω) a (ξ a) := by
  sorry

theorem measurable_bkConfigSet {ι : Type*} (F : Set ι) (ξ : ι → Bool) :
    Measurable (bkConfigSet F ξ) := by
  sorry

theorem measurableSet_comap_singleton_eval_bk {ι : Type*} (i : ι) (b : Bool) :
    MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = b} := by
  sorry

/-- **Single-coordinate finite energy, either value.** If `q ≤ p` and `q ≤ 1 - p`, then
`q · P(setCoord ω i b ∈ B) ≤ P(B)`. -/
theorem mul_measureReal_setCoord_le_bk {ι : Type*} (p : unitInterval) {q : ℝ} (hq : q ≤ p)
    (hq' : q ≤ 1 - p) {B : Set (ι → Bool)} (hB : MeasurableSet B) (i : ι) (b : Bool) :
    q * (bernoulliHomMeasure ι p).real {ω | setCoord ω i b ∈ B} ≤
      (bernoulliHomMeasure ι p).real B := by
  sorry

/-- **Finite energy.** Prescribing finitely many coordinates costs at most a factor `q ^ |s|`. -/
theorem pow_card_mul_measureReal_bkConfigSet_le {ι : Type*} (p : unitInterval) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ p) (hq' : q ≤ 1 - p) (s : Finset ι) (ξ : ι → Bool)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    q ^ s.card * (bernoulliHomMeasure ι p).real (bkConfigSet (s : Set ι) ξ ⁻¹' B) ≤
      (bernoulliHomMeasure ι p).real B := by
  sorry

/-! ### Walk lemmas -/

section Walks

variable {V : Type*} {G : SimpleGraph V}

/-- **First hit.** A walk from outside `S` to a vertex of `S` has a first vertex `w ∈ S`; the part
before it avoids `S`. -/
theorem bk_walk_first_hit {S : Set V} : ∀ {x y : V} (W : G.Walk x y), x ∉ S → y ∈ S →
    ∃ a w, w ∈ S ∧ G.Adj a w ∧ s(a, w) ∈ W.edges ∧ ∃ R : G.Walk x a,
      (∀ z ∈ R.support, z ∉ S) ∧ (∀ z ∈ R.support, z ∈ W.support) ∧
        ∀ e ∈ R.edges, e ∈ W.edges := by
  sorry

/-- The first step of a path that is not a single vertex. -/
theorem bk_path_first_step {x y : V} (P : G.Walk x y) (hP : P.IsPath) (hxy : x ≠ y) :
    ∃ a, G.Adj x a ∧ s(x, a) ∈ P.edges ∧ ∃ R : G.Walk a y,
      (∀ z ∈ R.support, z ∈ P.support ∧ z ≠ x) ∧ ∀ e ∈ R.edges, e ∈ P.edges := by
  sorry

/-- **Splitting a path at an interior vertex.** -/
theorem bk_path_split : ∀ {x y : V} (P : G.Walk x y), P.IsPath → ∀ w ∈ P.support, w ≠ x →
    w ≠ y → ∃ a₁ a₂, G.Adj w a₁ ∧ G.Adj w a₂ ∧ s(w, a₁) ∈ P.edges ∧ s(w, a₂) ∈ P.edges ∧
      ∃ (R₁ : G.Walk a₁ x) (R₂ : G.Walk a₂ y),
        (∀ z ∈ R₁.support, z ∈ P.support ∧ z ≠ w) ∧ (∀ z ∈ R₂.support, z ∈ P.support ∧ z ≠ w) ∧
        (∀ z ∈ R₁.support, z ∉ R₂.support) ∧ (∀ e ∈ R₁.edges, e ∈ P.edges) ∧
        ∀ e ∈ R₂.edges, e ∈ P.edges := by
  sorry

/-- Walks in a restricted graph stay in the restricting set. -/
theorem bk_support_subset_of_restrict {W : Set V} :
    ∀ {x y : V} (R : (bkRestrict G W).Walk x y), x ∈ W → ∀ z ∈ R.support, z ∈ W := by
  sorry

end Walks

/-! ### Local modification: creating a trifurcation -/

/-- Bonds with at least one endpoint in the box `[-m, m]²`. -/
def bkInside (m : ℕ) : Set gridGraphZ2.edgeSet :=
  {e | ∃ x ∈ (e : Sym2 (ℤ × ℤ)), x ∈ squareBox m}

theorem mem_squareBox_succ_of_mem {m : ℕ} {x : ℤ × ℤ} (hx : x ∈ squareBox m) :
    x ∈ squareBox (m + 1) := by
  sorry

theorem bkInside_finite (m : ℕ) : (bkInside m).Finite := by
  sorry

theorem mem_bkInside_iff {m : ℕ} {x y : ℤ × ℤ} (h : s(x, y) ∈ gridGraphZ2.edgeSet) :
    (⟨s(x, y), h⟩ : gridGraphZ2.edgeSet) ∈ bkInside m ↔ x ∈ squareBox m ∨ y ∈ squareBox m := by
  sorry

open Classical in
/-- The bond prescription opening exactly the bonds of `E`. -/
noncomputable def bkOpenOnly (E : Set (Sym2 (ℤ × ℤ))) : HarrisConfig :=
  fun e ↦ decide ((e : Sym2 (ℤ × ℤ)) ∈ E)

open Classical in
theorem bk_modified_adj_in {m : ℕ} {E : Set (Sym2 (ℤ × ℤ))} {ω : HarrisConfig} {x y : ℤ × ℤ}
    (hin : x ∈ squareBox m ∨ y ∈ squareBox m) :
    (gridGraphZ2.bondOpenGraph (bkConfigSet (bkInside m) (bkOpenOnly E) ω)).Adj x y ↔
      gridGraphZ2.Adj x y ∧ s(x, y) ∈ E := by
  sorry

theorem bk_modified_adj_out {m : ℕ} {E : Set (Sym2 (ℤ × ℤ))} {ω : HarrisConfig} {x y : ℤ × ℤ}
    (hx : x ∉ squareBox m) (hy : y ∉ squareBox m) :
    (gridGraphZ2.bondOpenGraph (bkConfigSet (bkInside m) (bkOpenOnly E) ω)).Adj x y ↔
      (gridGraphZ2.bondOpenGraph ω).Adj x y := by
  sorry

theorem harrisExtOpen_le (m : ℕ) (ω : HarrisConfig) :
    harrisExtOpen m ω ≤ gridGraphZ2.bondOpenGraph ω := by
  sorry

theorem not_mem_of_harrisExtOpen_reachable {m : ℕ} {ω : HarrisConfig} {x y : ℤ × ℤ}
    (h : (harrisExtOpen m ω).Reachable x y) (hx : x ∉ squareBox m) : y ∉ squareBox m := by
  sorry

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
  sorry

/-! ### Building the tripod inside the box -/

/-- The box `[-m, m]²` is connected inside itself, by a path. -/
theorem bk_box_path {m : ℕ} {x y : ℤ × ℤ} (hx : x ∈ squareBox m) (hy : y ∈ squareBox m) :
    ∃ W : gridGraphZ2.Walk x y, W.IsPath ∧ ∀ z ∈ W.support, z ∈ squareBox m := by
  sorry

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
  sorry

/-! ### Three infinite clusters give three exterior clusters of a box -/

/-- Three vertices `u i` outside `[-m, m]²`, each adjacent to the box, in three infinite and
pairwise distinct clusters of the bonds outside the box. -/
def bkOuter (m : ℕ) (u : Fin 3 → ℤ × ℤ) : Set HarrisConfig :=
  {ω | (∀ i, u i ∉ squareBox m ∧ ∃ b ∈ squareBox m, gridGraphZ2.Adj b (u i)) ∧
    (∀ i, ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) (u i)).Infinite) ∧
    ∀ i j, i ≠ j → ¬ (harrisExtOpen m ω).Reachable (u i) (u j)}

theorem measurableSet_bkOuter (m : ℕ) (u : Fin 3 → ℤ × ℤ) : MeasurableSet (bkOuter m u) := by
  sorry

/-- An infinite open cluster meeting the box leaves it through an exit bond into an infinite
exterior cluster that belongs to the same open cluster. -/
theorem bk_exists_exit {m : ℕ} {ω : HarrisConfig} {v : ℤ × ℤ} (hv : v ∈ squareBox m)
    (hinf : (gridGraphZ2.bondCluster ω v).Infinite) :
    ∃ b u, b ∈ squareBox m ∧ u ∉ squareBox m ∧ gridGraphZ2.Adj b u ∧
      (gridGraphZ2.bondOpenGraph ω).Reachable v u ∧
      ((harrisExtGraph m).bondCluster (harrisExtRestrict m ω) u).Infinite := by
  sorry

/-- **Three infinite clusters are seen by some box.** -/
theorem squareAtLeastInf_three_subset_iUnion_bkOuter :
    squareAtLeastInf 3 ⊆ ⋃ m : ℕ, ⋃ u : Fin 3 → ℤ × ℤ, bkOuter m u := by
  sorry

/-- **Local modification.** If `bkOuter m u` is nonempty, a fixed prescription of the bonds touching
the box turns every configuration of `bkOuter m u` into one with a trifurcation. -/
theorem bk_exists_modification {m : ℕ} {u : Fin 3 → ℤ × ℤ} (hne : (bkOuter m u).Nonempty) :
    ∃ (w : ℤ × ℤ) (ξ : HarrisConfig),
      bkOuter m u ⊆ bkConfigSet (bkInside m) ξ ⁻¹' bkTrif w := by
  sorry

/-! ### Burton–Keane -/

/-- **No three infinite clusters.** For `0 < p < 1`, almost surely there are not three distinct
infinite open clusters. -/
theorem bondMeasure_squareAtLeastInf_three_eq_zero (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : gridGraphZ2.bondMeasure p (squareAtLeastInf 3) = 0 := by
  sorry

/-- **Burton–Keane uniqueness on the square lattice.** For `0 < p < 1`, almost surely there are no
two distinct infinite open clusters. -/
theorem burtonKeane_square (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2) = 0 := by
  sorry

/-! ### Dual uniqueness at `p = 1/2` and the remaining planar lemma -/

theorem unitInterval_symm_harrisHalf : unitInterval.symm harrisHalf = harrisHalf := by
  sorry

/-- **Uniqueness of the infinite dual cluster at `p = 1/2`.** The dual configuration of critical
bond percolation is again critical bond percolation (PaperLib's planar duality), so it almost
surely has no two distinct infinite open clusters. -/
theorem burtonKeane_dual_half :
    (gridGraphZ2.bondMeasure harrisHalf).real
      (planarDualConfigEquiv ⁻¹' squareAtLeastInf 2) = 0 := by
  sorry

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
  sorry

end Coelestis.CriticalPhenomena
