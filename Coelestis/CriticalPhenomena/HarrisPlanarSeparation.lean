import Coelestis.CriticalPhenomena.BurtonKeaneTrifurcation

/-!
# CP-17 · Zhang's planar separation lemma and the Harris–Kesten theorem

**Theory.** Harris–Kesten: for Bernoulli bond percolation on `ℤ²` at `p = 1/2` the open cluster
of a vertex is almost surely finite (`θ(1/2) = 0`), and the critical probability is `1/2`.
`Coelestis.CriticalPhenomena.BurtonKeaneTrifurcation` reduced this to one deterministic planar
statement, `HarrisPlanarSeparation n`: if all four exterior primal arms of the box `[-n, n]²`
(`harrisArm n`, leaving the box to the right, top, left and bottom and continuing to infinity
outside the box) and all four exterior dual arms (the same events for the dual configuration
`planarDualConfigEquiv ω`, in PaperLib's dual coordinates where the dual vertex `(a, b)` sits at
`(a + 1/2, b + 1/2)`) occur, then there are two distinct infinite primal clusters or two distinct
infinite dual clusters. This file proves it for every `n` (`harrisPlanarSeparation`) and hence
`harrisKesten_square`. Catalogue id: CP-17.

**Setting and assumptions.** Purely deterministic: an arbitrary configuration
`ω : gridGraphZ2.edgeSet → Bool` and its PaperLib dual. No probability is used here; the
probabilistic inputs (arm amplification, Burton–Keane uniqueness of the primal and of the dual
infinite cluster at `p = 1/2`) are imported from `HarrisArmBound` and `BurtonKeaneTrifurcation`.

**Discrete Jordan argument (no Jordan curve theorem).** For a lattice walk `P` and a dual
vertex `z`, `rayIndex P z ∈ ZMod 2` counts the steps of `P` crossed by the horizontal ray from
`z` to the right; for a dual walk `Q` and a primal vertex `x`, `leftRayIndex Q x` counts the steps
of `Q` crossed by the horizontal ray from `x` to the left; `crossNum P Q` counts the crossings of
a primal step of `P` with a dual step of `Q` (`DualCross`, which is exactly PaperLib's edge
duality `planarDualEdgeEquiv`). The single local identity `zhang_pair_identity` (a finite case
check) sums to the crossing identity `rayIndex_add_crossNum`:
`rayIndex P z + rayIndex P z' + crossNum P Q = leftRayIndex Q u + leftRayIndex Q v`
for `P : u ⇝ v` and `Q : z ⇝ z'`. For closed walks the indices vanish far away
(`rayIndex_closed_far`, `leftRayIndex_closed_far`).

**Proof sketch of the planar lemma.** Suppose neither two infinite primal nor two infinite dual
clusters exist. Then the left and right primal arm starts `l`, `r` are joined by an open path
`γ`, and the top and bottom dual arm starts `t`, `b` by a dual-open path `δ`. Close them inside
the boxes: `C = γ ++ P` with `P : r → bR ⇝ bL → l` (exit bonds plus a walk inside `[-n, n]²`) and
`D = δ ++ Q` with `Q : b → bI ⇝ tI → t` inside the dual box. Open primal and dual-open steps never
cross (`not_dualCross_of_open`), exterior dual steps never cross primal steps inside the box and
vice versa (`not_dualCross_box_ext`, `not_dualCross_ext_box`). Following the infinite dual arms to
far points gives `rayIndex C t = rayIndex C b = 0`; following the primal arms gives
`leftRayIndex D l = leftRayIndex D r = 0`. The crossing identity then forces `crossNum P Q = 0`,
while a direct count with the same identity gives `crossNum P Q = 1`, because `r` lies right of
the dual box and `Q` runs from below the box to above it. Contradiction.

**Not covered.** Nothing beyond the bond model on `ℤ²` already fixed in `HarrisArmBound`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open SimpleGraph Combinatorics.Grid

/-! ### Crossing predicates -/

/-- The indicator of a decidable proposition in `ZMod 2`. -/
def zInd (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

/-- The step `p — q` is a vertical primal bond crossed by the rightward horizontal ray from the dual
vertex `z` (at `(z.1 + 1/2, z.2 + 1/2)` in the plane). -/
def RayCross (p q z : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∧ z.1 + 1 ≤ p.1 ∧ ((p.2 = z.2 ∧ q.2 = z.2 + 1) ∨ (q.2 = z.2 ∧ p.2 = z.2 + 1))

instance (p q z : ℤ × ℤ) : Decidable (RayCross p q z) := by unfold RayCross; infer_instance

/-- The dual step `s — t` is vertical and crosses the leftward horizontal ray from the primal
vertex `w`. -/
def LeftRayCross (s t w : ℤ × ℤ) : Prop :=
  s.1 = t.1 ∧ s.1 + 1 ≤ w.1 ∧ ((s.2 + 1 = w.2 ∧ t.2 = w.2) ∨ (t.2 + 1 = w.2 ∧ s.2 = w.2))

instance (s t w : ℤ × ℤ) : Decidable (LeftRayCross s t w) := by
  unfold LeftRayCross; infer_instance

/-- The dual step `s — t` crosses the primal step `p — q`, i.e. they are dual bonds under
PaperLib's `planarDualEdgeEquiv`. -/
def DualCross (p q s t : ℤ × ℤ) : Prop :=
  (s.2 = t.2 ∧ p.1 = q.1 ∧ ((s.1 + 1 = t.1 ∧ p.1 = t.1) ∨ (t.1 + 1 = s.1 ∧ p.1 = s.1)) ∧
      ((p.2 = s.2 ∧ q.2 = s.2 + 1) ∨ (q.2 = s.2 ∧ p.2 = s.2 + 1))) ∨
    (s.1 = t.1 ∧ p.2 = q.2 ∧ ((s.2 + 1 = t.2 ∧ p.2 = t.2) ∨ (t.2 + 1 = s.2 ∧ p.2 = s.2)) ∧
      ((p.1 = s.1 ∧ q.1 = s.1 + 1) ∨ (q.1 = s.1 ∧ p.1 = s.1 + 1)))

instance (p q s t : ℤ × ℤ) : Decidable (DualCross p q s t) := by
  unfold DualCross; infer_instance

/-- Normalises lattice adjacency to the four unit steps. -/
theorem grid_adj_cases {p q : ℤ × ℤ} (h : gridGraphZ2.Adj p q) :
    q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
  rw [gridGraphZ2_adj] at h
  obtain ⟨q1, q2⟩ := q
  simp only [Prod.mk.injEq]
  omega

/-- Decides an identity between `zInd` values whose conditions are linear in the coordinates. -/
local macro "zind_decide" : tactic => `(tactic| (
  try simp only [left_eq_add, add_eq_left, one_ne_zero, false_and, and_false, false_or, or_false,
    true_and, add_assoc, Int.reduceAdd, add_right_inj, add_left_inj, and_self, or_self,
    sub_eq_add_neg, neg_add_cancel, add_zero, Int.reduceNeg, ite_false] at *
  try split_ifs
  all_goals try simp only [false_and, false_or, or_false, not_false_eq_true, Int.reduceEq] at *
  all_goals first | decide | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- **Local crossing identity.** For a primal step `p — q` and a dual step `s — t`: the change of
the right-ray crossing of `p — q` between `s` and `t`, plus the crossing of the two steps, equals
the change of the left-ray crossing of `s — t` between `p` and `q` (in `ZMod 2`). -/
theorem zhang_pair_identity {p q s t : ℤ × ℤ} (hpq : gridGraphZ2.Adj p q)
    (hst : gridGraphZ2.Adj s t) :
    zInd (RayCross p q s) + zInd (RayCross p q t) + zInd (DualCross p q s t) =
      zInd (LeftRayCross s t p) + zInd (LeftRayCross s t q) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨s1, s2⟩ := s
  rcases grid_adj_cases hpq with rfl | rfl | rfl | rfl <;>
  rcases grid_adj_cases hst with rfl | rfl | rfl | rfl <;>
  · simp only [zInd, RayCross, LeftRayCross, DualCross]
    zind_decide
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

section WalkSums

variable {G G' : SimpleGraph (ℤ × ℤ)}

def dartSum (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ} (w : G.Walk u v) : ZMod 2 :=
  (w.darts.map fun d => f d.fst d.snd).sum
@[simp]
theorem dartSum_nil (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) (u : ℤ × ℤ) :
    dartSum f (Walk.nil : G.Walk u u) = 0 := by
  simp [dartSum]
@[simp]
theorem dartSum_cons (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v x : ℤ × ℤ} (h : G.Adj u v)
    (w : G.Walk v x) : dartSum f (Walk.cons h w) = f u v + dartSum f w := by
  simp [dartSum]

theorem dartSum_append (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v x : ℤ × ℤ} (w : G.Walk u v)
    (w' : G.Walk v x) : dartSum f (w.append w') = dartSum f w + dartSum f w' := by
  simp [dartSum, Walk.darts_append]

theorem dartSum_add (f g : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ} (w : G.Walk u v) :
    dartSum (fun a b => f a b + g a b) w = dartSum f w + dartSum g w := by
  simp [dartSum, List.sum_map_add]

theorem dartSum_congr {f g : ℤ × ℤ → ℤ × ℤ → ZMod 2} {u v : ℤ × ℤ} (w : G.Walk u v)
    (h : ∀ d ∈ w.darts, f d.fst d.snd = g d.fst d.snd) : dartSum f w = dartSum g w := by
  unfold dartSum
  congr 1
  exact List.map_congr_left h

theorem dartSum_eq_zero {f : ℤ × ℤ → ℤ × ℤ → ZMod 2} {u v : ℤ × ℤ} (w : G.Walk u v)
    (h : ∀ d ∈ w.darts, f d.fst d.snd = 0) : dartSum f w = 0 := by
  rw [dartSum_congr w (g := fun _ _ => 0) h]
  simp [dartSum]

theorem dartSum_telescope (g : ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ} (w : G.Walk u v) :
    dartSum (fun a b => g a + g b) w = g u + g v := by
  induction w with
  | nil => simp [zmod2_add_self]
  | @cons a b c h p ih =>
    rw [dartSum_cons, ih]
    calc g a + g b + (g b + g c) = g a + (g b + g b) + g c := by ring
      _ = g a + g c := by rw [zmod2_add_self, add_zero]

theorem dartSum_mapLe (hle : G ≤ G') (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ}
    (w : G.Walk u v) : dartSum f (w.mapLe hle) = dartSum f w := by
  induction w with
  | nil => rfl
  | @cons a b c h p ih =>
    simp only [Walk.mapLe, Walk.map_cons, dartSum_cons] at ih ⊢
    rw [ih]
    rfl

theorem mem_darts_mapLe (hle : G ≤ G') {u v : ℤ × ℤ} (w : G.Walk u v) {d : G'.Dart}
    (hd : d ∈ (w.mapLe hle).darts) : ∃ d' ∈ w.darts, d'.fst = d.fst ∧ d'.snd = d.snd := by
  rw [Walk.mapLe, Walk.darts_map, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  exact ⟨d', hd', rfl, rfl⟩

/-- Parity of the steps of `w` crossed by the rightward horizontal ray from the dual vertex `z`. -/
def rayIndex {u v : ℤ × ℤ} (w : G.Walk u v) (z : ℤ × ℤ) : ZMod 2 :=
  dartSum (fun p q => zInd (RayCross p q z)) w

/-- Parity of the dual steps of `w` crossed by the leftward horizontal ray from the primal
vertex `x`. -/
def leftRayIndex {u v : ℤ × ℤ} (w : G.Walk u v) (x : ℤ × ℤ) : ZMod 2 :=
  dartSum (fun s t => zInd (LeftRayCross s t x)) w

/-- Parity of the number of crossings between a primal walk and a dual walk. -/
def crossNum {u v z z' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z') : ZMod 2 :=
  dartSum (fun p q => dartSum (fun s t => zInd (DualCross p q s t)) Q) P

theorem crossNum_append_left {u v x z z' : ℤ × ℤ} (P : G.Walk u v) (P' : G.Walk v x)
    (Q : G'.Walk z z') : crossNum (P.append P') Q = crossNum P Q + crossNum P' Q :=
  dartSum_append _ P P'

theorem crossNum_append_right {u v z z' z'' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z')
    (Q' : G'.Walk z' z'') : crossNum P (Q.append Q') = crossNum P Q + crossNum P Q' := by
  unfold crossNum
  simp only [dartSum_append]
  exact dartSum_add _ _ P

theorem crossNum_eq_zero {u v z z' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z')
    (h : ∀ d ∈ P.darts, ∀ d' ∈ Q.darts, ¬ DualCross d.fst d.snd d'.fst d'.snd) :
    crossNum P Q = 0 :=
  dartSum_eq_zero P fun d hd => dartSum_eq_zero Q fun d' hd' => by
    simp only [zInd, h d hd d' hd', ite_false]

/-- **Discrete crossing identity.** For a primal walk `P : u → v` and a dual walk `Q : z → z'`,
the change of the ray index of `P` along `Q` plus the number of crossings is the change of the
left-ray index of `Q` between the endpoints of `P` (all modulo 2). -/
theorem rayIndex_add_crossNum (hG : G ≤ gridGraphZ2) (hG' : G' ≤ gridGraphZ2)
    {u v z z' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z') :
    rayIndex P z + rayIndex P z' + crossNum P Q = leftRayIndex Q u + leftRayIndex Q v := by
  have step : ∀ d ∈ P.darts,
      zInd (RayCross d.fst d.snd z) + zInd (RayCross d.fst d.snd z') +
          dartSum (fun s t => zInd (DualCross d.fst d.snd s t)) Q =
        leftRayIndex Q d.fst + leftRayIndex Q d.snd := by
    intro d _
    rw [← dartSum_telescope (fun s => zInd (RayCross d.fst d.snd s)) Q, ← dartSum_add]
    unfold leftRayIndex
    rw [← dartSum_add]
    exact dartSum_congr Q fun d' _ => zhang_pair_identity (hG d.adj) (hG' d'.adj)
  calc rayIndex P z + rayIndex P z' + crossNum P Q
      = dartSum (fun p q => zInd (RayCross p q z) + zInd (RayCross p q z') +
          dartSum (fun s t => zInd (DualCross p q s t)) Q) P := by
        simp only [rayIndex, crossNum, dartSum_add]
    _ = dartSum (fun p q => leftRayIndex Q p + leftRayIndex Q q) P := dartSum_congr P step
    _ = leftRayIndex Q u + leftRayIndex Q v := dartSum_telescope _ P

/-- The ray index of a closed walk vanishes at dual vertices outside a box containing the walk. -/
theorem rayIndex_closed_far (hG : G ≤ gridGraphZ2) {u : ℤ × ℤ} (C : G.Walk u u) {R : ℕ}
    (hC : ∀ x ∈ C.support, x ∈ squareBox R) {z : ℤ × ℤ} (hz : z ∉ squareBox R) :
    rayIndex C z = 0 := by
  have hz' : (R : ℤ) < z.1 ∨ z.1 < -(R : ℤ) ∨ (R : ℤ) < z.2 ∨ z.2 < -(R : ℤ) := by
    simp only [squareBox, Set.mem_ofPred_eq] at hz
    omega
  let g : ℤ × ℤ → ZMod 2 := fun x => if z.1 < -(R : ℤ) then zInd (x.2 ≤ z.2) else 0
  have h : ∀ d ∈ C.darts, zInd (RayCross d.fst d.snd z) = g d.fst + g d.snd := by
    intro d hd
    have h1 := hC _ (C.dart_fst_mem_support_of_mem_darts hd)
    have h2 := hC _ (C.dart_snd_mem_support_of_mem_darts hd)
    have hadj := hG d.adj
    generalize d.fst = p at h1 h2 hadj ⊢
    generalize d.snd = q at h1 h2 hadj ⊢
    simp only [squareBox, Set.mem_ofPred_eq] at h1 h2
    have hb : -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2 ∧ p.2 ≤ R ∧
        -(R : ℤ) ≤ q.1 ∧ q.1 ≤ R ∧ -(R : ℤ) ≤ q.2 ∧ q.2 ≤ R := by omega
    clear h1 h2
    obtain ⟨p1, p2⟩ := p
    rcases grid_adj_cases hadj with rfl | rfl | rfl | rfl <;>
    · simp only [g, zInd, RayCross] at hb ⊢
      zind_decide
  rw [rayIndex, dartSum_congr (f := fun p q => zInd (RayCross p q z))
    (g := fun a b => g a + g b) C h, dartSum_telescope]
  exact zmod2_add_self _

/-- The left-ray index of a closed dual walk vanishes at primal vertices outside a box containing
the walk. -/
theorem leftRayIndex_closed_far (hG : G ≤ gridGraphZ2) {u : ℤ × ℤ} (C : G.Walk u u) {R : ℕ}
    (hC : ∀ x ∈ C.support, x ∈ squareBox R) {w : ℤ × ℤ} (hw : w ∉ squareBox R) :
    leftRayIndex C w = 0 := by
  have hw' : (R : ℤ) < w.1 ∨ w.1 < -(R : ℤ) ∨ (R : ℤ) < w.2 ∨ w.2 < -(R : ℤ) := by
    simp only [squareBox, Set.mem_ofPred_eq] at hw
    omega
  let g : ℤ × ℤ → ZMod 2 := fun x => if (R : ℤ) < w.1 then zInd (x.2 ≤ w.2 - 1) else 0
  have h : ∀ d ∈ C.darts, zInd (LeftRayCross d.fst d.snd w) = g d.fst + g d.snd := by
    intro d hd
    have h1 := hC _ (C.dart_fst_mem_support_of_mem_darts hd)
    have h2 := hC _ (C.dart_snd_mem_support_of_mem_darts hd)
    have hadj := hG d.adj
    generalize d.fst = p at h1 h2 hadj ⊢
    generalize d.snd = q at h1 h2 hadj ⊢
    simp only [squareBox, Set.mem_ofPred_eq] at h1 h2
    have hb : -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2 ∧ p.2 ≤ R ∧
        -(R : ℤ) ≤ q.1 ∧ q.1 ≤ R ∧ -(R : ℤ) ≤ q.2 ∧ q.2 ≤ R := by omega
    clear h1 h2
    obtain ⟨p1, p2⟩ := p
    rcases grid_adj_cases hadj with rfl | rfl | rfl | rfl <;>
    · simp only [g, zInd, LeftRayCross] at hb ⊢
      zind_decide
  rw [leftRayIndex, dartSum_congr (f := fun s t => zInd (LeftRayCross s t w))
    (g := fun a b => g a + g b) C h, dartSum_telescope]
  exact zmod2_add_self _

end WalkSums


/-! ### Primal and dual steps that can never cross -/

/-- Closes an equality of lattice bonds given by explicit endpoints. -/
local macro "edge_omega" : tactic => `(tactic| (
  apply Subtype.ext
  simp only [coe_horizGridEdge, coe_vertGridEdge, Sym2.eq_iff, Prod.mk.injEq, true_and,
    and_true] <;> omega))

/-- An open primal bond and an open dual bond (of the dual configuration) never cross. -/
theorem not_dualCross_of_open {ω : HarrisConfig} {p q s t : ℤ × ℤ}
    (hpq : (gridGraphZ2.bondOpenGraph ω).Adj p q)
    (hst : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Adj s t) :
    ¬ DualCross p q s t := by
  intro hc
  obtain ⟨hadj, hω⟩ := hpq
  obtain ⟨hadj', hη⟩ := hst
  rw [planarDualConfigEquiv_apply] at hη
  have key : planarDualEdgeEquiv.symm ⟨s(s, t), gridGraphZ2.mem_edgeSet.mpr hadj'⟩ =
      ⟨s(p, q), gridGraphZ2.mem_edgeSet.mpr hadj⟩ := by
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    obtain ⟨s1, s2⟩ := s
    obtain ⟨t1, t2⟩ := t
    simp only [DualCross] at hc
    rcases hc with ⟨h2, hp1, (⟨ht, hpt⟩ | ⟨ht, hps⟩), hpq2⟩ |
      ⟨h1, hp2, (⟨ht, hpt⟩ | ⟨ht, hps⟩), hpq1⟩
    · have he : (⟨s((s1, s2), (t1, t2)), gridGraphZ2.mem_edgeSet.mpr hadj'⟩ :
          gridGraphZ2.edgeSet) = horizGridEdge s1 s2 := by
        edge_omega
      rw [he, planarDualEdgeEquiv_symm_horizGridEdge]
      edge_omega
    · have he : (⟨s((s1, s2), (t1, t2)), gridGraphZ2.mem_edgeSet.mpr hadj'⟩ :
          gridGraphZ2.edgeSet) = horizGridEdge t1 t2 := by
        edge_omega
      rw [he, planarDualEdgeEquiv_symm_horizGridEdge]
      edge_omega
    · have he : (⟨s((s1, s2), (t1, t2)), gridGraphZ2.mem_edgeSet.mpr hadj'⟩ :
          gridGraphZ2.edgeSet) = vertGridEdge s1 s2 := by
        edge_omega
      rw [he, planarDualEdgeEquiv_symm_vertGridEdge]
      edge_omega
    · have he : (⟨s((s1, s2), (t1, t2)), gridGraphZ2.mem_edgeSet.mpr hadj'⟩ :
          gridGraphZ2.edgeSet) = vertGridEdge t1 t2 := by
        edge_omega
      rw [he, planarDualEdgeEquiv_symm_vertGridEdge]
      edge_omega
  rw [key] at hη
  simp [hω] at hη

/-- A primal bond inside the box `[-n, n]²` is never crossed by a dual bond with both dual
endpoints outside the (dual) box. -/
theorem not_dualCross_box_ext {n : ℕ} {p q s t : ℤ × ℤ} (hp : p ∈ squareBox n)
    (hq : q ∈ squareBox n) (hs : s ∉ squareBox n) (ht : t ∉ squareBox n) :
    ¬ DualCross p q s t := by
  simp only [squareBox, Set.mem_ofPred_eq, DualCross] at *
  omega

/-- A primal bond with both endpoints outside the box is never crossed by a dual bond with both
dual endpoints inside the (dual) box. -/
theorem not_dualCross_ext_box {n : ℕ} {p q s t : ℤ × ℤ} (hp : p ∉ squareBox n)
    (hq : q ∉ squareBox n) (hs : s ∈ squareBox n) (ht : t ∈ squareBox n) :
    ¬ DualCross p q s t := by
  simp only [squareBox, Set.mem_ofPred_eq, DualCross] at *
  omega

/-! ### Auxiliary walks -/

/-- Any two vertices of the box `[-n, n]²` are joined by a lattice walk inside the box. -/
theorem exists_walk_in_squareBox (n : ℕ) : ∀ (k : ℕ) (u v : ℤ × ℤ),
    (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = k → u ∈ squareBox n → v ∈ squareBox n →
      ∃ w : gridGraphZ2.Walk u v, ∀ x ∈ w.support, x ∈ squareBox n := by
  intro k
  induction k with
  | zero =>
    intro u v hk hu _
    obtain rfl : u = v := Prod.ext (by omega) (by omega)
    exact ⟨Walk.nil, fun x hx => by
      rw [Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ hu⟩
  | succ k ih =>
    intro u v hk hu hv
    have hnext : ∃ u' : ℤ × ℤ, gridGraphZ2.Adj u u' ∧ u' ∈ squareBox n ∧
        (u'.1 - v.1).natAbs + (u'.2 - v.2).natAbs = k := by
      simp only [squareBox, Set.mem_ofPred_eq] at hu hv
      by_cases h1 : u.1 < v.1
      · exact ⟨(u.1 + 1, u.2), by simp only [gridGraphZ2_adj]; omega,
          by simp only [squareBox, Set.mem_ofPred_eq]; omega, by simp only; omega⟩
      by_cases h2 : v.1 < u.1
      · exact ⟨(u.1 - 1, u.2), by simp only [gridGraphZ2_adj]; omega,
          by simp only [squareBox, Set.mem_ofPred_eq]; omega, by simp only; omega⟩
      by_cases h3 : u.2 < v.2
      · exact ⟨(u.1, u.2 + 1), by simp only [gridGraphZ2_adj]; omega,
          by simp only [squareBox, Set.mem_ofPred_eq]; omega, by simp only; omega⟩
      · exact ⟨(u.1, u.2 - 1), by simp only [gridGraphZ2_adj]; omega,
          by simp only [squareBox, Set.mem_ofPred_eq]; omega, by simp only; omega⟩
    obtain ⟨u', hadj, hu', hk'⟩ := hnext
    obtain ⟨w, hw⟩ := ih u' v hk' hu' hv
    refine ⟨Walk.cons hadj w, fun x hx => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact hw x hx

theorem exists_squareBox_bound (L : List (ℤ × ℤ)) : ∃ R : ℕ, ∀ x ∈ L, x ∈ squareBox R := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + a.1.natAbs + a.2.natAbs, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [squareBox, Set.mem_ofPred_eq]
      omega
    · have := hR x hx
      simp only [squareBox, Set.mem_ofPred_eq] at this ⊢
      omega

theorem exists_not_mem_squareBox {S : Set (ℤ × ℤ)} (hS : S.Infinite) (R : ℕ) :
    ∃ x ∈ S, x ∉ squareBox R := by
  by_contra h
  push Not at h
  exact hS ((squareBox_finite R).subset h)

/-- The darts of the bridge walk `r → bR ⇝ bL → ℓ`. -/
theorem darts_bridge {r bR bL l : ℤ × ℤ} (h1 : gridGraphZ2.Adj r bR)
    (π : gridGraphZ2.Walk bR bL) (h2 : gridGraphZ2.Adj bL l) (Pr : ℤ × ℤ → ℤ × ℤ → Prop)
    (H1 : Pr r bR) (Hπ : ∀ d ∈ π.darts, Pr d.fst d.snd) (H2 : Pr bL l) :
    ∀ d ∈ (Walk.cons h1 (π.append (Walk.cons h2 Walk.nil))).darts, Pr d.fst d.snd := by
  intro d hd
  simp only [Walk.darts_cons, Walk.darts_append, Walk.darts_nil, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | hd | rfl
  · exact H1
  · exact Hπ d hd
  · exact H2

theorem support_bridge {r bR bL l : ℤ × ℤ} (h1 : gridGraphZ2.Adj r bR)
    (π : gridGraphZ2.Walk bR bL) (h2 : gridGraphZ2.Adj bL l) (Pr : ℤ × ℤ → Prop)
    (H1 : Pr r) (Hπ : ∀ x ∈ π.support, Pr x) (H2 : Pr l) :
    ∀ x ∈ (Walk.cons h1 (π.append (Walk.cons h2 Walk.nil))).support, Pr x := by
  intro x hx
  rw [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at hx
  rcases hx with rfl | hx | hx
  · exact H1
  · exact Hπ x hx
  · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Hπ _ π.end_mem_support
    · exact H2

/-! ### Zhang's planar separation -/

theorem exit_right {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (1, 0)) : x.1 = n + 1 ∧ -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  subst h
  obtain ⟨b1, b2⟩ := b
  simp only [squareBox, Set.mem_ofPred_eq, Prod.mk_add_mk] at hb hx ⊢
  omega

theorem exit_left {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (-1, 0)) : x.1 = -(n : ℤ) - 1 ∧ -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  subst h
  obtain ⟨b1, b2⟩ := b
  simp only [squareBox, Set.mem_ofPred_eq, Prod.mk_add_mk] at hb hx ⊢
  omega

theorem exit_up {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (0, 1)) : x.2 = n + 1 ∧ -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n := by
  subst h
  obtain ⟨b1, b2⟩ := b
  simp only [squareBox, Set.mem_ofPred_eq, Prod.mk_add_mk] at hb hx ⊢
  omega

theorem exit_down {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (0, -1)) : x.2 = -(n : ℤ) - 1 ∧ -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n := by
  subst h
  obtain ⟨b1, b2⟩ := b
  simp only [squareBox, Set.mem_ofPred_eq, Prod.mk_add_mk] at hb hx ⊢
  omega

/-- **Zhang's planar lemma, deterministic core.** Exterior primal arms leaving `[-n, n]²` to the
right and to the left, exterior dual arms leaving the dual box upwards and downwards, an open
primal path joining the two primal arms and an open dual path joining the two dual arms cannot
all coexist. -/
theorem harris_planar_false {n : ℕ} {ω : HarrisConfig}
    {bR r bL l tI t bI b : ℤ × ℤ}
    (hbR : bR ∈ squareBox n) (hr : r ∉ squareBox n) (hr' : r = bR + (1, 0))
    (hRo : (gridGraphZ2.bondOpenGraph ω).Adj bR r)
    (hRi : ((harrisExtGraph n).bondCluster (harrisExtRestrict n ω) r).Infinite)
    (hbL : bL ∈ squareBox n) (hl : l ∉ squareBox n) (hl' : l = bL + (-1, 0))
    (hLo : (gridGraphZ2.bondOpenGraph ω).Adj bL l)
    (hLi : ((harrisExtGraph n).bondCluster (harrisExtRestrict n ω) l).Infinite)
    (htI : tI ∈ squareBox n) (ht : t ∉ squareBox n) (ht' : t = tI + (0, 1))
    (hTo : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Adj tI t)
    (hTi : ((harrisExtGraph n).bondCluster
      (harrisExtRestrict n (planarDualConfigEquiv ω)) t).Infinite)
    (hbI : bI ∈ squareBox n) (hb : b ∉ squareBox n) (hb' : b = bI + (0, -1))
    (hBo : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Adj bI b)
    (hBi : ((harrisExtGraph n).bondCluster
      (harrisExtRestrict n (planarDualConfigEquiv ω)) b).Infinite)
    (hγ : (gridGraphZ2.bondOpenGraph ω).Reachable l r)
    (hδ : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Reachable t b) : False := by
  set η := planarDualConfigEquiv ω with hη
  -- coordinates of the exits
  obtain ⟨hr1, hr2, hr3⟩ := exit_right hbR hr hr'
  obtain ⟨hl1, hl2, hl3⟩ := exit_left hbL hl hl'
  obtain ⟨ht1, ht2, ht3⟩ := exit_up htI ht ht'
  obtain ⟨hb1, hb2, hb3⟩ := exit_down hbI hb hb'
  have hO : gridGraphZ2.bondOpenGraph ω ≤ gridGraphZ2 := gridGraphZ2.bondOpenGraph_le ω
  have hD : gridGraphZ2.bondOpenGraph η ≤ gridGraphZ2 := gridGraphZ2.bondOpenGraph_le η
  have hEle : ∀ ζ : HarrisConfig,
      (harrisExtGraph n).bondOpenGraph (harrisExtRestrict n ζ) ≤ gridGraphZ2 := fun ζ _ _ h =>
    ((harrisExtOpen_adj n ζ _ _).mp h).1.1
  -- the walks
  obtain ⟨γ⟩ := hγ
  obtain ⟨δ⟩ := hδ
  obtain ⟨π, hπ⟩ := exists_walk_in_squareBox n _ bR bL rfl hbR hbL
  obtain ⟨π', hπ'⟩ := exists_walk_in_squareBox n _ bI tI rfl hbI htI
  let γ' : gridGraphZ2.Walk l r := γ.mapLe hO
  let δ' : gridGraphZ2.Walk t b := δ.mapLe hD
  let P : gridGraphZ2.Walk r l := Walk.cons (hO hRo.symm) (π.append (Walk.cons (hO hLo) Walk.nil))
  let Q : gridGraphZ2.Walk b t :=
    Walk.cons (hD hBo.symm) (π'.append (Walk.cons (hD hTo) Walk.nil))
  let C : gridGraphZ2.Walk l l := γ'.append P
  let D : gridGraphZ2.Walk t t := δ'.append Q
  -- classification of the steps
  have hγd : ∀ d ∈ γ'.darts, (gridGraphZ2.bondOpenGraph ω).Adj d.fst d.snd := by
    intro d hd
    obtain ⟨d', _, h1, h2⟩ := mem_darts_mapLe hO γ hd
    exact h1 ▸ h2 ▸ d'.adj
  have hδd : ∀ d ∈ δ'.darts, (gridGraphZ2.bondOpenGraph η).Adj d.fst d.snd := by
    intro d hd
    obtain ⟨d', _, h1, h2⟩ := mem_darts_mapLe hD δ hd
    exact h1 ▸ h2 ▸ d'.adj
  have hPd : ∀ d ∈ P.darts, (gridGraphZ2.bondOpenGraph ω).Adj d.fst d.snd ∨
      (d.fst ∈ squareBox n ∧ d.snd ∈ squareBox n) :=
    darts_bridge _ π _ (fun x y => (gridGraphZ2.bondOpenGraph ω).Adj x y ∨
      (x ∈ squareBox n ∧ y ∈ squareBox n)) (Or.inl hRo.symm)
      (fun d hd => Or.inr ⟨hπ _ (π.dart_fst_mem_support_of_mem_darts hd),
        hπ _ (π.dart_snd_mem_support_of_mem_darts hd)⟩) (Or.inl hLo)
  have hQd : ∀ d ∈ Q.darts, (gridGraphZ2.bondOpenGraph η).Adj d.fst d.snd ∨
      (d.fst ∈ squareBox n ∧ d.snd ∈ squareBox n) :=
    darts_bridge _ π' _ (fun x y => (gridGraphZ2.bondOpenGraph η).Adj x y ∨
      (x ∈ squareBox n ∧ y ∈ squareBox n)) (Or.inl hBo.symm)
      (fun d hd => Or.inr ⟨hπ' _ (π'.dart_fst_mem_support_of_mem_darts hd),
        hπ' _ (π'.dart_snd_mem_support_of_mem_darts hd)⟩) (Or.inl hTo)
  have hCd : ∀ d ∈ C.darts, (gridGraphZ2.bondOpenGraph ω).Adj d.fst d.snd ∨
      (d.fst ∈ squareBox n ∧ d.snd ∈ squareBox n) := by
    intro d hd
    rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd
    · exact Or.inl (hγd d hd)
    · exact hPd d hd
  have hDd : ∀ d ∈ D.darts, (gridGraphZ2.bondOpenGraph η).Adj d.fst d.snd ∨
      (d.fst ∈ squareBox n ∧ d.snd ∈ squareBox n) := by
    intro d hd
    rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd
    · exact Or.inl (hδd d hd)
    · exact hQd d hd
  -- bounds and far points on the arms
  obtain ⟨RC, hRC⟩ := exists_squareBox_bound C.support
  obtain ⟨RD, hRD⟩ := exists_squareBox_bound D.support
  -- (1) the ray index of `C` vanishes at the starts of the dual arms
  have hCarm : ∀ {z : ℤ × ℤ}, ((harrisExtGraph n).bondCluster (harrisExtRestrict n η) z).Infinite →
      rayIndex C z = 0 := by
    intro z hz
    obtain ⟨w, hw, hwfar⟩ := exists_not_mem_squareBox hz RC
    obtain ⟨A⟩ := hw
    have hcross : crossNum C A = 0 := crossNum_eq_zero C A fun d hd d' hd' => by
      have hA := (harrisExtOpen_adj n η _ _).mp d'.adj
      rcases hCd d hd with ho | ⟨h1, h2⟩
      · exact not_dualCross_of_open ho hA.1
      · exact not_dualCross_box_ext h1 h2 hA.2.1 hA.2.2
    have key := rayIndex_add_crossNum le_rfl (hEle η) C A
    rw [hcross, rayIndex_closed_far le_rfl C hRC hwfar, zmod2_add_self (leftRayIndex A l)] at key
    simpa only [add_zero] using key
  have hCt : rayIndex C t = 0 := hCarm hTi
  have hCb : rayIndex C b = 0 := hCarm hBi
  -- (2) the left index of `D` vanishes at the starts of the primal arms
  have hDarm : ∀ {z : ℤ × ℤ}, ((harrisExtGraph n).bondCluster (harrisExtRestrict n ω) z).Infinite →
      leftRayIndex D z = 0 := by
    intro z hz
    obtain ⟨w, hw, hwfar⟩ := exists_not_mem_squareBox hz RD
    obtain ⟨A⟩ := hw
    have hcross : crossNum A D = 0 := crossNum_eq_zero A D fun d hd d' hd' => by
      have hA := (harrisExtOpen_adj n ω _ _).mp d.adj
      rcases hDd d' hd' with ho | ⟨h1, h2⟩
      · exact not_dualCross_of_open hA.1 ho
      · exact not_dualCross_ext_box hA.2.1 hA.2.2 h1 h2
    have key := rayIndex_add_crossNum (hEle ω) le_rfl A D
    rw [hcross, leftRayIndex_closed_far le_rfl D hRD hwfar, zmod2_add_self (rayIndex A t)] at key
    simp only [add_zero] at key
    exact key.symm
  have hDl : leftRayIndex D l = 0 := hDarm hLi
  have hDr : leftRayIndex D r = 0 := hDarm hRi
  -- (3) the four crossing counts
  have hγδ : crossNum γ' δ' = 0 := crossNum_eq_zero γ' δ' fun d hd d' hd' =>
    not_dualCross_of_open (hγd d hd) (hδd d' hd')
  have hCδ : crossNum C δ' = 0 := by
    have key := rayIndex_add_crossNum le_rfl le_rfl C δ'
    rw [hCt, hCb, zmod2_add_self (leftRayIndex δ' l)] at key
    simpa only [zero_add] using key
  have hγD : crossNum γ' D = 0 := by
    have key := rayIndex_add_crossNum le_rfl le_rfl γ' D
    rw [zmod2_add_self (rayIndex γ' t), hDl, hDr] at key
    simpa only [zero_add, add_zero] using key
  have hCD : crossNum C D = 0 := by
    have key := rayIndex_add_crossNum le_rfl le_rfl C D
    rw [zmod2_add_self (rayIndex C t), zmod2_add_self (leftRayIndex D l)] at key
    simpa only [zero_add] using key
  have hPQ0 : crossNum P Q = 0 := by
    have e1 : crossNum C D = crossNum γ' D + crossNum P D := crossNum_append_left γ' P D
    have e2 : crossNum P D = crossNum P δ' + crossNum P Q := crossNum_append_right P δ' Q
    have e3 : crossNum C δ' = crossNum γ' δ' + crossNum P δ' := crossNum_append_left γ' P δ'
    rw [hCδ, hγδ, zero_add] at e3
    rw [hCD, hγD, zero_add, e2, ← e3, zero_add] at e1
    exact e1.symm
  -- (4) the geometric count: the bridges `P` and `Q` cross an odd number of times
  have hPsupp : ∀ x ∈ P.support, x.2.natAbs ≤ n :=
    support_bridge _ π _ (fun x => x.2.natAbs ≤ n) (by omega) (fun x hx => (hπ x hx).2)
      (by omega)
  have hQsupp : ∀ x ∈ Q.support, x.1.natAbs ≤ n :=
    support_bridge _ π' _ (fun x => x.1.natAbs ≤ n) (by omega) (fun x hx => (hπ' x hx).1)
      (by omega)
  have hPb : rayIndex P b = 0 := dartSum_eq_zero P fun d hd => by
    have h1 := hPsupp _ (P.dart_fst_mem_support_of_mem_darts hd)
    have h2 := hPsupp _ (P.dart_snd_mem_support_of_mem_darts hd)
    rw [zInd, ite_eq_right_iff]
    intro hc
    exfalso
    unfold RayCross at hc
    omega
  have hPt : rayIndex P t = 0 := dartSum_eq_zero P fun d hd => by
    have h1 := hPsupp _ (P.dart_fst_mem_support_of_mem_darts hd)
    have h2 := hPsupp _ (P.dart_snd_mem_support_of_mem_darts hd)
    rw [zInd, ite_eq_right_iff]
    intro hc
    exfalso
    unfold RayCross at hc
    omega
  have hQl : leftRayIndex Q l = 0 := dartSum_eq_zero Q fun d hd => by
    have h1 := hQsupp _ (Q.dart_fst_mem_support_of_mem_darts hd)
    rw [zInd, ite_eq_right_iff]
    intro hc
    exfalso
    unfold LeftRayCross at hc
    omega
  have hQr : leftRayIndex Q r = 1 := by
    have h : ∀ d ∈ Q.darts, zInd (LeftRayCross d.fst d.snd r) =
        zInd (d.fst.2 ≤ r.2 - 1) + zInd (d.snd.2 ≤ r.2 - 1) := by
      intro d hd
      have h1 := hQsupp _ (Q.dart_fst_mem_support_of_mem_darts hd)
      have h2 := hQsupp _ (Q.dart_snd_mem_support_of_mem_darts hd)
      have hadj := d.adj
      generalize d.fst = p at h1 h2 hadj ⊢
      generalize d.snd = q at h1 h2 hadj ⊢
      obtain ⟨p1, p2⟩ := p
      rcases grid_adj_cases hadj with rfl | rfl | rfl | rfl <;>
      · simp only [zInd, LeftRayCross] at h1 h2 ⊢
        zind_decide
    rw [leftRayIndex, dartSum_congr (f := fun s t => zInd (LeftRayCross s t r))
      (g := fun a b => zInd (a.2 ≤ r.2 - 1) + zInd (b.2 ≤ r.2 - 1)) Q h,
      dartSum_telescope (fun a => zInd (a.2 ≤ r.2 - 1))]
    simp only [zInd]
    split_ifs <;> first | decide | (exfalso; omega)
  have key := rayIndex_add_crossNum le_rfl le_rfl P Q
  rw [hPb, hPt, hPQ0, hQl, hQr] at key
  exact absurd key (by decide)

/-- **Planar separation lemma (CP-17).** For every box `[-n, n]²`, the joint occurrence of the
four exterior primal arms and the four exterior dual arms forces two distinct infinite primal
clusters or two distinct infinite dual clusters. -/
theorem harrisPlanarSeparation (n : ℕ) : HarrisPlanarSeparation n := by
  intro ω hω
  obtain ⟨hP, hDual⟩ := hω
  rw [Set.mem_preimage] at hDual
  have hP' := Set.mem_iInter.mp hP
  have hD' := Set.mem_iInter.mp hDual
  obtain ⟨qR, ⟨hR1, hR2, hR3⟩, hRo, hRi⟩ := (mem_harrisArmDir n _ ω).mp (hP' 0)
  obtain ⟨qL, ⟨hL1, hL2, hL3⟩, hLo, hLi⟩ := (mem_harrisArmDir n _ ω).mp (hP' 2)
  obtain ⟨qT, ⟨hT1, hT2, hT3⟩, hTo, hTi⟩ := (mem_harrisArmDir n _ _).mp (hD' 1)
  obtain ⟨qB, ⟨hB1, hB2, hB3⟩, hBo, hBi⟩ := (mem_harrisArmDir n _ _).mp (hD' 3)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  obtain ⟨hnP, hnD⟩ := hnot
  -- exterior clusters are contained in full clusters
  have hsub : ∀ (ζ : HarrisConfig) (v : ℤ × ℤ),
      (harrisExtGraph n).bondCluster (harrisExtRestrict n ζ) v ⊆ gridGraphZ2.bondCluster ζ v :=
    fun ζ v x hx => SimpleGraph.Reachable.mono
      (fun a b h => ((harrisExtOpen_adj n ζ a b).mp h).1) hx
  have hconn : ∀ (ζ : HarrisConfig) (u v : ℤ × ℤ), ζ ∉ squareAtLeastInf 2 →
      (gridGraphZ2.bondCluster ζ u).Infinite → (gridGraphZ2.bondCluster ζ v).Infinite →
        (gridGraphZ2.bondOpenGraph ζ).Reachable u v := by
    intro ζ u v hζ hu hv
    by_contra huv
    refine hζ ⟨![u, v], fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hu
      · exact hv
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact huv
      · exact fun h => huv h.symm
      · exact absurd rfl hij
  have hγ := hconn ω qL.2 qR.2 hnP ((hLi).mono (hsub ω qL.2)) ((hRi).mono (hsub ω qR.2))
  have hδ := hconn _ qT.2 qB.2 hnD ((hTi).mono (hsub _ qT.2)) ((hBi).mono (hsub _ qB.2))
  exact harris_planar_false hR1 hR2 hR3 hRo hRi hL1 hL2 hL3 hLo hLi hT1 hT2 hT3 hTo hTi
    hB1 hB2 hB3 hBo hBi hγ hδ

/-- **Harris–Kesten theorem (CP-17).** For critical bond percolation on `ℤ²`, `θ(1/2) = 0` and
`p_c = 1/2`. -/
theorem harrisKesten_square (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 :=
  harrisKesten_of_harrisPlanarSeparation
    (Filter.Frequently.of_forall fun n => harrisPlanarSeparation n) x

end Coelestis.CriticalPhenomena

/-!
## CP-50 / CP-49 · The primal–dual arm exclusion hypothesis holds

Theory: Harris–Kesten threshold for square-lattice Bernoulli bond percolation at `p = 1/2`.

Setting: nearest-neighbour bonds of `ℤ²`, each open independently with probability `1/2`, and
the planar dual configuration in PaperLib's coordinates. For the box `[-n, n]²`, `harrisArm n`
are the four exterior primal arms and `harrisJoint` intersects them with the four dual arms.

CP-50.3 (`harrisKesten_of_harrisArm_exclusion`) and its general form CP-49.3
(`harrisKesten_of_arm_exclusion`, instantiated at `A = harrisArm`) assume
`hsep : ∃ᶠ n, P(harrisJoint (harrisArm n)) = 0`. This module proves that hypothesis for every
`n`, with no assumption.

Proof sketch: Zhang's planar separation lemma (CP-51.3, `harrisPlanarSeparation`) puts the joint
arm event inside the union of "two distinct infinite primal clusters" and "two distinct infinite
dual clusters". Burton–Keane uniqueness (CP-47.3 at `p = 1/2`, and CP-47.4 for the dual) gives
both events probability zero; subadditivity finishes. The same calculation is the body of
CP-47.5; here it is stated as a standalone result on the arm events.

Not covered: the general CP-49.3 for arbitrary increasing equiprobable events, where the joint
exclusion is not true in general.

Catalogue ids: CP-50 (discharges `hsep` of CP-50.3), CP-49 (instance `A = harrisArm`).
Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory SimpleGraph Combinatorics.Grid

set_option autoImplicit false

/-- **Primal–dual arm exclusion.** For every box `[-n, n]²`, at `p = 1/2` the four exterior
primal arms and the four exterior dual arms almost surely do not all occur. -/
theorem harrisJoint_harrisArm_real_eq_zero (n : ℕ) :
    (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n)) = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  calc (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n))
      ≤ (gridGraphZ2.bondMeasure harrisHalf).real
          (squareAtLeastInf 2 ∪ planarDualConfigEquiv ⁻¹' squareAtLeastInf 2) :=
        measureReal_mono (show harrisJoint (harrisArm n) ⊆
          squareAtLeastInf 2 ∪ planarDualConfigEquiv ⁻¹' squareAtLeastInf 2 from
            harrisPlanarSeparation n)
    _ ≤ (gridGraphZ2.bondMeasure harrisHalf).real (squareAtLeastInf 2) +
          (gridGraphZ2.bondMeasure harrisHalf).real
            (planarDualConfigEquiv ⁻¹' squareAtLeastInf 2) := measureReal_union_le _ _
    _ = 0 := by
        rw [burtonKeane_square harrisHalf (by norm_num [harrisHalf]) (by norm_num [harrisHalf]),
          burtonKeane_dual_half, add_zero]

/-- The hypothesis `hsep` of CP-50.3 (and of CP-49.3 at `A = harrisArm`) holds. -/
theorem harrisArm_exclusion_frequently :
    ∃ᶠ n in atTop,
      (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n)) = 0 :=
  Frequently.of_forall harrisJoint_harrisArm_real_eq_zero

/-- CP-50.3 with its arm-exclusion hypothesis discharged: `θ(1/2) = 0` and `p_c = 1/2`. -/
theorem harrisKesten_square_of_harrisArm (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 :=
  harrisKesten_of_harrisArm_exclusion harrisArm_exclusion_frequently x

end Coelestis.CriticalPhenomena
