import CoelestisStatements.CriticalPhenomena.BurtonKeaneTrifurcation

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

/-- **Local crossing identity.** For a primal step `p — q` and a dual step `s — t`: the change of
the right-ray crossing of `p — q` between `s` and `t`, plus the crossing of the two steps, equals
the change of the left-ray crossing of `s — t` between `p` and `q` (in `ZMod 2`). -/
theorem zhang_pair_identity {p q s t : ℤ × ℤ} (hpq : gridGraphZ2.Adj p q)
    (hst : gridGraphZ2.Adj s t) :
    zInd (RayCross p q s) + zInd (RayCross p q t) + zInd (DualCross p q s t) =
      zInd (LeftRayCross s t p) + zInd (LeftRayCross s t q) := by
  sorry

/-- Proof auxiliary · The four nearest-neighbour directions on the square grid. -/
theorem grid_adj_cases {p q : ℤ × ℤ} (h : gridGraphZ2.Adj p q) :
    q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
  sorry

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  sorry

section WalkSums

variable {G G' : SimpleGraph (ℤ × ℤ)}

def dartSum (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ} (w : G.Walk u v) : ZMod 2 :=
  (w.darts.map fun d => f d.fst d.snd).sum

@[simp]
theorem dartSum_nil (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) (u : ℤ × ℤ) :
    dartSum f (Walk.nil : G.Walk u u) = 0 := by
  sorry

@[simp]
theorem dartSum_cons (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v x : ℤ × ℤ} (h : G.Adj u v)
    (w : G.Walk v x) : dartSum f (Walk.cons h w) = f u v + dartSum f w := by
  sorry

theorem dartSum_mapLe (hle : G ≤ G') (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ}
    (w : G.Walk u v) : dartSum f (w.mapLe hle) = dartSum f w := by
  sorry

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

/-- **Discrete crossing identity.** For a primal walk `P : u → v` and a dual walk `Q : z → z'`,
the change of the ray index of `P` along `Q` plus the number of crossings is the change of the
left-ray index of `Q` between the endpoints of `P` (all modulo 2). -/
theorem rayIndex_add_crossNum (hG : G ≤ gridGraphZ2) (hG' : G' ≤ gridGraphZ2)
    {u v z z' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z') :
    rayIndex P z + rayIndex P z' + crossNum P Q = leftRayIndex Q u + leftRayIndex Q v := by
  sorry

/-- The ray index of a closed walk vanishes at dual vertices outside a box containing the walk. -/
theorem rayIndex_closed_far (hG : G ≤ gridGraphZ2) {u : ℤ × ℤ} (C : G.Walk u u) {R : ℕ}
    (hC : ∀ x ∈ C.support, x ∈ squareBox R) {z : ℤ × ℤ} (hz : z ∉ squareBox R) :
    rayIndex C z = 0 := by
  sorry

/-- The left-ray index of a closed dual walk vanishes at primal vertices outside a box containing
the walk. -/
theorem leftRayIndex_closed_far (hG : G ≤ gridGraphZ2) {u : ℤ × ℤ} (C : G.Walk u u) {R : ℕ}
    (hC : ∀ x ∈ C.support, x ∈ squareBox R) {w : ℤ × ℤ} (hw : w ∉ squareBox R) :
    leftRayIndex C w = 0 := by
  sorry

/-- Formalization result · Dart sum under walk concatenation. -/
theorem dartSum_append (f : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v x : ℤ × ℤ} (w : G.Walk u v)
    (w' : G.Walk v x) : dartSum f (w.append w') = dartSum f w + dartSum f w' := by
  sorry

/-- Formalization result · Additivity of dart weights in a walk sum. -/
theorem dartSum_add (f g : ℤ × ℤ → ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ} (w : G.Walk u v) :
    dartSum (fun a b => f a b + g a b) w = dartSum f w + dartSum g w := by
  sorry

/-- Proof auxiliary · Dart sum depends only on weights along the walk. -/
theorem dartSum_congr {f g : ℤ × ℤ → ℤ × ℤ → ZMod 2} {u v : ℤ × ℤ} (w : G.Walk u v)
    (h : ∀ d ∈ w.darts, f d.fst d.snd = g d.fst d.snd) : dartSum f w = dartSum g w := by
  sorry

/-- Proof auxiliary · Zero dart weights give zero walk sum. -/
theorem dartSum_eq_zero {f : ℤ × ℤ → ℤ × ℤ → ZMod 2} {u v : ℤ × ℤ} (w : G.Walk u v)
    (h : ∀ d ∈ w.darts, f d.fst d.snd = 0) : dartSum f w = 0 := by
  sorry

/-- Formalization result · Endpoint telescoping of dart sums modulo two. -/
theorem dartSum_telescope (g : ℤ × ℤ → ZMod 2) {u v : ℤ × ℤ} (w : G.Walk u v) :
    dartSum (fun a b => g a + g b) w = g u + g v := by
  sorry

/-- Proof auxiliary · Darts of an included walk have corresponding original darts. -/
theorem mem_darts_mapLe (hle : G ≤ G') {u v : ℤ × ℤ} (w : G.Walk u v) {d : G'.Dart}
    (hd : d ∈ (w.mapLe hle).darts) : ∃ d' ∈ w.darts, d'.fst = d.fst ∧ d'.snd = d.snd := by
  sorry

/-- Formalization result · Crossing parity is additive in the first walk. -/
theorem crossNum_append_left {u v x z z' : ℤ × ℤ} (P : G.Walk u v) (P' : G.Walk v x)
    (Q : G'.Walk z z') : crossNum (P.append P') Q = crossNum P Q + crossNum P' Q := by
  sorry

/-- Formalization result · Crossing parity is additive in the second walk. -/
theorem crossNum_append_right {u v z z' z'' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z')
    (Q' : G'.Walk z' z'') : crossNum P (Q.append Q') = crossNum P Q + crossNum P Q' := by
  sorry

/-- Proof auxiliary · Absence of crossings implies zero crossing parity. -/
theorem crossNum_eq_zero {u v z z' : ℤ × ℤ} (P : G.Walk u v) (Q : G'.Walk z z')
    (h : ∀ d ∈ P.darts, ∀ d' ∈ Q.darts, ¬ DualCross d.fst d.snd d'.fst d'.snd) :
    crossNum P Q = 0 := by
  sorry

end WalkSums

/-! ### Primal and dual steps that can never cross -/

/-- An open primal bond and an open dual bond (of the dual configuration) never cross. -/
theorem not_dualCross_of_open {ω : HarrisConfig} {p q s t : ℤ × ℤ}
    (hpq : (gridGraphZ2.bondOpenGraph ω).Adj p q)
    (hst : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Adj s t) :
    ¬ DualCross p q s t := by
  sorry

/-- A primal bond inside the box `[-n, n]²` is never crossed by a dual bond with both dual
endpoints outside the (dual) box. -/
theorem not_dualCross_box_ext {n : ℕ} {p q s t : ℤ × ℤ} (hp : p ∈ squareBox n)
    (hq : q ∈ squareBox n) (hs : s ∉ squareBox n) (ht : t ∉ squareBox n) :
    ¬ DualCross p q s t := by
  sorry

/-- A primal bond with both endpoints outside the box is never crossed by a dual bond with both
dual endpoints inside the (dual) box. -/
theorem not_dualCross_ext_box {n : ℕ} {p q s t : ℤ × ℤ} (hp : p ∉ squareBox n)
    (hq : q ∉ squareBox n) (hs : s ∈ squareBox n) (ht : t ∈ squareBox n) :
    ¬ DualCross p q s t := by
  sorry

/-! ### Zhang's planar separation -/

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
  sorry

/-- **Planar separation lemma (CP-17).** For every box `[-n, n]²`, the joint occurrence of the
four exterior primal arms and the four exterior dual arms forces two distinct infinite primal
clusters or two distinct infinite dual clusters. -/
theorem harrisPlanarSeparation (n : ℕ) : HarrisPlanarSeparation n := by
  sorry

/-- **Harris–Kesten theorem (CP-17).** For critical bond percolation on `ℤ²`, `θ(1/2) = 0` and
`p_c = 1/2`. -/
theorem harrisKesten_square (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

/-- Formalization result · Square lattice boxes are connected by walks inside the box. -/
theorem exists_walk_in_squareBox (n : ℕ) : ∀ (k : ℕ) (u v : ℤ × ℤ),
    (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = k → u ∈ squareBox n → v ∈ squareBox n →
      ∃ w : gridGraphZ2.Walk u v, ∀ x ∈ w.support, x ∈ squareBox n := by
  sorry

/-- Proof auxiliary · Every finite lattice list lies inside a square box. -/
theorem exists_squareBox_bound (L : List (ℤ × ℤ)) : ∃ R : ℕ, ∀ x ∈ L, x ∈ squareBox R := by
  sorry

/-- Proof auxiliary · Every infinite lattice set meets the exterior of each square box. -/
theorem exists_not_mem_squareBox {S : Set (ℤ × ℤ)} (hS : S.Infinite) (R : ℕ) :
    ∃ x ∈ S, x ∉ squareBox R := by
  sorry

/-- Proof auxiliary · Dart predicates extend across the two ends of a bridged walk. -/
theorem darts_bridge {r bR bL l : ℤ × ℤ} (h1 : gridGraphZ2.Adj r bR)
    (π : gridGraphZ2.Walk bR bL) (h2 : gridGraphZ2.Adj bL l) (Pr : ℤ × ℤ → ℤ × ℤ → Prop)
    (H1 : Pr r bR) (Hπ : ∀ d ∈ π.darts, Pr d.fst d.snd) (H2 : Pr bL l) :
    ∀ d ∈ (Walk.cons h1 (π.append (Walk.cons h2 Walk.nil))).darts, Pr d.fst d.snd := by
  sorry

/-- Proof auxiliary · Vertex predicates extend across the two ends of a bridged walk. -/
theorem support_bridge {r bR bL l : ℤ × ℤ} (h1 : gridGraphZ2.Adj r bR)
    (π : gridGraphZ2.Walk bR bL) (h2 : gridGraphZ2.Adj bL l) (Pr : ℤ × ℤ → Prop)
    (H1 : Pr r) (Hπ : ∀ x ∈ π.support, Pr x) (H2 : Pr l) :
    ∀ x ∈ (Walk.cons h1 (π.append (Walk.cons h2 Walk.nil))).support, Pr x := by
  sorry

/-- Proof auxiliary · A rightward exit lands on the right boundary of the enlarged box. -/
theorem exit_right {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (1, 0)) : x.1 = n + 1 ∧ -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  sorry

/-- Proof auxiliary · A leftward exit lands on the left boundary of the enlarged box. -/
theorem exit_left {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (-1, 0)) : x.1 = -(n : ℤ) - 1 ∧ -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  sorry

/-- Proof auxiliary · An upward exit lands on the top boundary of the enlarged box. -/
theorem exit_up {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (0, 1)) : x.2 = n + 1 ∧ -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n := by
  sorry

/-- Proof auxiliary · A downward exit lands on the bottom boundary of the enlarged box. -/
theorem exit_down {n : ℕ} {b x : ℤ × ℤ} (hb : b ∈ squareBox n) (hx : x ∉ squareBox n)
    (h : x = b + (0, -1)) : x.2 = -(n : ℤ) - 1 ∧ -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n := by
  sorry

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
Statement mirror of the proof module; proofs are `sorry`.
Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory SimpleGraph Combinatorics.Grid

set_option autoImplicit false

/-- **Primal–dual arm exclusion.** For every box `[-n, n]²`, at `p = 1/2` the four exterior
primal arms and the four exterior dual arms almost surely do not all occur. -/
theorem harrisJoint_harrisArm_real_eq_zero (n : ℕ) :
    (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n)) = 0 := by
  sorry

/-- The hypothesis `hsep` of CP-50.3 (and of CP-49.3 at `A = harrisArm`) holds. -/
theorem harrisArm_exclusion_frequently :
    ∃ᶠ n in atTop,
      (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n)) = 0 := by
  sorry

/-- CP-50.3 with its arm-exclusion hypothesis discharged: `θ(1/2) = 0` and `p_c = 1/2`. -/
theorem harrisKesten_square_of_harrisArm (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
