import Coelestis.CriticalPhenomena.HarrisTurningEventBound
import Mathlib.Tactic

/-!
# CP-130 · Gluing two turning events across the lower square

The right turning event supplies a vertical crossing of the lower square
attached to the right side. Reflecting about (x=n/2) supplies the left
turning event. A horizontal open crossing of the lower square meets both
vertical walks. The four contact vertices can be joined inside the original
open graph. Translating the resulting walk gives a horizontal crossing
of the ordinary rectangle of length (2m-n) and height (2n).

This is the deterministic gluing in Bollobás and Riordan,
arXiv:math/0410359, Corollary 7 and Figure 4. It is independent of the
probabilistic turning-event bound.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set
open scoped Classical

namespace Coelestis.CriticalPhenomena

/-- Pull back bond states along a square-grid automorphism. -/
def harrisGluePull (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) : HarrisConfig :=
  fun a ↦ ω (e.toHom.mapEdgeSet a)

/-- The right turning event viewed across the vertical line of reflection. -/
def harrisLeftTurningEvent (m n : ℤ) : Set HarrisConfig :=
  harrisGluePull (gridReflectXIso.trans (gridTranslateIso (n, 0))) ⁻¹' harrisTurningEvent m n

/-- Crossing the union rectangle with its left edge at (n-m). -/
def harrisGluedCrossingEvent (m n : ℤ) : Set HarrisConfig :=
  harrisGluePull (gridTranslateIso (n - m, 0)) ⁻¹' harrisOpenRectangleCrossing (2 * m - n) (2 * n)

private def openPullIso (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) :
    gridGraphZ2.bondOpenGraph (harrisGluePull e ω) ≃g gridGraphZ2.bondOpenGraph ω where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (gridGraphZ2.bondOpenGraph ω).Adj (e u) (e v) ↔
      (gridGraphZ2.bondOpenGraph (harrisGluePull e ω)).Adj u v
    simp only [bondOpenGraph_adj]
    exact ⟨fun ⟨h, he⟩ ↦ ⟨e.map_adj_iff.mp h, he⟩, fun ⟨h, he⟩ ↦ ⟨e.map_adj_iff.mpr h, he⟩⟩

private theorem glue_mask_adj {R : Set (ℤ × ℤ)} {ω : HarrisConfig} {a b : ℤ × ℤ} :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig R ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj a b ∧ a ∈ R ∧ b ∈ R := by
  simp only [bondOpenGraph_adj, harrisOpenStripConfig, harrisStripConfig,
    MeasurableEquiv.apply_symm_apply, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h, he⟩
    split at he
    · exact ⟨⟨h, he⟩, ‹a ∈ R ∧ b ∈ R›⟩
    · contradiction
  · rintro ⟨⟨h, he⟩, ha, hb⟩
    exact ⟨h, by simpa only [ite_eq_left (And.intro ha hb)] using he⟩

private theorem glue_mask_walk_support {R : Set (ℤ × ℤ)} {ω : HarrisConfig} {a b : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig R ω)).Walk a b) (ha : a ∈ R) :
    ∀ x ∈ P.support, x ∈ R := by
  induction P with
  | nil => simpa
  | cons h _ ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun heq ↦ heq ▸ ha) (ih (glue_mask_adj.mp h).2.2 x)

private theorem glue_mask_reachable {R : Set (ℤ × ℤ)} {ω : HarrisConfig} {a b : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph ω).Walk a b) (hR : ∀ x ∈ P.support, x ∈ R) :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig R ω)).Reachable a b := by
  refine ⟨P.transfer _ ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    exact (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig R ω)).mem_edgeSet.mpr
      (glue_mask_adj.mpr ⟨(gridGraphZ2.bondOpenGraph ω).mem_edgeSet.mp (P.edges_subset_edgeSet he),
        hR x (P.fst_mem_support_of_mem_edges he), hR y (P.snd_mem_support_of_mem_edges he)⟩)

private theorem glued_turn_witness {m n : ℤ} (hnm : n ≤ m) {ω : HarrisConfig}
    (h : ω ∈ harrisTurningEvent m n) :
    ∃ (u v z c : ℤ × ℤ), ∃ P : (gridGraphZ2.bondOpenGraph ω).Walk u v,
      ∃ Q : (gridGraphZ2.bondOpenGraph ω).Walk z c,
      u.2 = 0 ∧ v.2 = n ∧ z.1 = m ∧ c ∈ P.support ∧
      (∀ x ∈ P.support, 0 ≤ x.1 ∧ x.1 ≤ n ∧ 0 ≤ x.2 ∧ x.2 ≤ n) ∧
      (∀ x ∈ Q.support, 0 ≤ x.1 ∧ x.1 ≤ m ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 * n) := by
  obtain ⟨u, v, P, ⟨hu, hv, hP, hOpen⟩, c, hc, z, hz, hz₀, hzHeight, ⟨Q⟩⟩ := h
  let P' := P.transfer _ hOpen
  let Q' := Q.mapLe (fun _ _ h ↦ (glue_mask_adj.mp h).1)
  have hzR : 0 ≤ z.1 ∧ z.1 ≤ m ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 * n := by
    have hAtC := hP c hc
    exact ⟨by omega, hz.le, hz₀, hzHeight⟩
  refine ⟨u, v, z, c, P', Q', hu, hv, hz, ?_, ?_, ?_⟩
  · simpa only [P', Walk.support_transfer] using hc
  · simpa only [P', Walk.support_transfer] using hP
  · simpa only [Q', Walk.support_mapLe_eq_support, mem_ofPred_eq] using glue_mask_walk_support Q hzR

private theorem glued_middle_witness {n : ℤ} {ω : HarrisConfig}
    (h : ω ∈ harrisOpenRectangleCrossing n n) :
    ∃ (a b : ℤ × ℤ), ∃ P : (gridGraphZ2.bondOpenGraph ω).Walk a b,
      a.1 = 0 ∧ b.1 = n ∧ ∀ x ∈ P.support, 0 ≤ x.1 ∧ x.1 ≤ n ∧ 0 ≤ x.2 ∧ x.2 ≤ n := by
  obtain ⟨a, ha, ha₀, b, _, hb, ⟨P⟩⟩ := h
  let P' := P.mapLe (fun _ _ h ↦ (glue_mask_adj.mp h).1)
  refine ⟨a, b, P', ha₀, hb, ?_⟩
  simpa only [P', Walk.support_mapLe_eq_support, mem_ofPred_eq] using glue_mask_walk_support P ha

private theorem glue_walk_between {G : SimpleGraph (ℤ × ℤ)} {a b c d : ℤ × ℤ}
    (P : G.Walk a b) (hc : c ∈ P.support) (hd : d ∈ P.support) :
    ∃ W : G.Walk c d, ∀ x ∈ W.support, x ∈ P.support := by
  refine ⟨(P.takeUntil c hc).reverse.append (P.takeUntil d hd), ?_⟩
  intro x hx
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
  exact hx.elim (fun h ↦ P.support_takeUntil_subset_support hc h)
    (fun h ↦ P.support_takeUntil_subset_support hd h)

private theorem glue_append_support {G : SimpleGraph (ℤ × ℤ)} {u v z : ℤ × ℤ}
    {A : (ℤ × ℤ) → Prop} {P : G.Walk u v} {Q : G.Walk v z}
    (hP : ∀ x ∈ P.support, A x) (hQ : ∀ x ∈ Q.support, A x) :
    ∀ x ∈ (P.append Q).support, A x := by
  intro x hx
  rw [Walk.mem_support_append_iff] at hx
  exact hx.elim (hP x) (hQ x)

private theorem reflect_vertical_apply (n : ℤ) (p : ℤ × ℤ) :
    (gridReflectXIso.trans (gridTranslateIso (n, 0))) p = (n - p.1, p.2) := by
  change (-p.1 + n, p.2 + 0) = _
  rw [add_zero, add_comm, sub_eq_add_neg]

/-- Two reflected turns and a lower-square crossing glue to a crossing
of the full rectangle with left edge (n-m) and right edge (m). -/
theorem harris_turns_and_square_crossing_glue (m n : ℤ) (hn : 0 ≤ n) (hm : n ≤ m) :
    harrisTurningEvent m n ∩ harrisLeftTurningEvent m n ∩ harrisOpenRectangleCrossing n n ⊆
      harrisGluedCrossingEvent m n := by
  intro ω ⟨⟨hRight, hLeft⟩, hMiddle⟩
  let f := gridReflectXIso.trans (gridTranslateIso (n, 0))
  let G := gridGraphZ2.bondOpenGraph ω
  let iso := openPullIso f ω
  have hF (x : ℤ × ℤ) : f x = (n - x.1, x.2) := reflect_vertical_apply n x
  change harrisGluePull f ω ∈ harrisTurningEvent m n at hLeft
  obtain ⟨_, _, rightStart, _, rightVertical, rightAttach,
    hRightBottom, hRightTop, hRightStart, hRightContact, hPR, hQR⟩ := glued_turn_witness hm hRight
  obtain ⟨u, v, z, c, P, Q, hu, hv, hz, hc, hP, hQ⟩ := glued_turn_witness hm hLeft
  obtain ⟨a, b, S, ha, hb, hS⟩ := glued_middle_witness hMiddle
  let leftVertical := P.map iso.toHom
  let leftAttach := Q.map iso.toHom
  have hPL (x : ℤ × ℤ) (hx : x ∈ leftVertical.support) :
      0 ≤ x.1 ∧ x.1 ≤ n ∧ 0 ≤ x.2 ∧ x.2 ≤ n := by
    rw [show leftVertical.support = P.support.map iso.toHom from P.support_map iso.toHom] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := hP y hy
    change 0 ≤ (f y).1 ∧ (f y).1 ≤ n ∧ 0 ≤ (f y).2 ∧ (f y).2 ≤ n
    rw [hF]
    exact ⟨by dsimp; omega, by dsimp; omega, hy'.2.2⟩
  have hQL (x : ℤ × ℤ) (hx : x ∈ leftAttach.support) :
      n - m ≤ x.1 ∧ x.1 ≤ m ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 * n := by
    rw [show leftAttach.support = Q.support.map iso.toHom from Q.support_map iso.toHom] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := hQ y hy
    change n - m ≤ (f y).1 ∧ (f y).1 ≤ m ∧ 0 ≤ (f y).2 ∧ (f y).2 ≤ 2 * n
    rw [hF]
    exact ⟨by dsimp; omega, by dsimp; omega, hy'.2.2⟩
  have huL : (f u).2 = 0 := by rw [hF]; exact hu
  have hvL : (f v).2 = n := by rw [hF]; exact hv
  have hcL : f c ∈ leftVertical.support := by
    rw [show leftVertical.support = P.support.map iso.toHom from P.support_map iso.toHom]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  let hG : G ≤ gridGraphZ2 := gridGraphZ2.bondOpenGraph_le _
  obtain ⟨x, hxS, hxL⟩ := harris_rectangle_walks_share_vertex 0 n 0 n
    (S.mapLe hG) (leftVertical.mapLe hG) ha hb huL hvL
    (by simpa only [Walk.support_mapLe_eq_support] using hS)
    (by simpa only [Walk.support_mapLe_eq_support] using hPL)
  obtain ⟨y, hyS, hyR⟩ := harris_rectangle_walks_share_vertex 0 n 0 n
    (S.mapLe hG) (rightVertical.mapLe hG) ha hb hRightBottom hRightTop
    (by simpa only [Walk.support_mapLe_eq_support] using hS)
    (by simpa only [Walk.support_mapLe_eq_support] using hPR)
  rw [Walk.support_mapLe_eq_support] at hxS hxL hyS hyR
  obtain ⟨L, hL⟩ := glue_walk_between leftVertical hcL hxL
  obtain ⟨M, hM⟩ := glue_walk_between S hxS hyS
  obtain ⟨R, hR⟩ := glue_walk_between rightVertical hyR hRightContact
  let W := (((leftAttach.append L).append M).append R).append rightAttach.reverse
  have hDouble : n ≤ 2 * n := by linarith only [hn]
  let bounds (t : ℤ × ℤ) : Prop := n - m ≤ t.1 ∧ t.1 ≤ m ∧ 0 ≤ t.2 ∧ t.2 ≤ 2 * n
  have hFromSquare (t : ℤ × ℤ) (h : 0 ≤ t.1 ∧ t.1 ≤ n ∧ 0 ≤ t.2 ∧ t.2 ≤ n) : bounds t :=
    ⟨by omega, h.2.1.trans hm, h.2.2.1, h.2.2.2.trans hDouble⟩
  have hLeftVertical (t : ℤ × ℤ) (ht : t ∈ L.support) : bounds t :=
    hFromSquare t (hPL t (hL t ht))
  have hMiddleSegment (t : ℤ × ℤ) (ht : t ∈ M.support) : bounds t :=
    hFromSquare t (hS t (hM t ht))
  have hRightVertical (t : ℤ × ℤ) (ht : t ∈ R.support) : bounds t :=
    hFromSquare t (hPR t (hR t ht))
  have hRightSegment (t : ℤ × ℤ) (ht : t ∈ rightAttach.reverse.support) : bounds t := by
    rw [Walk.support_reverse, List.mem_reverse] at ht
    have ht' := hQR t ht
    exact ⟨by omega, ht'.2⟩
  have hW : ∀ t ∈ W.support, bounds t :=
    glue_append_support (glue_append_support (glue_append_support (glue_append_support
      hQL hLeftVertical) hMiddleSegment) hRightVertical) hRightSegment
  let e := gridTranslateIso (n - m, 0)
  let back := (openPullIso e ω).symm
  let W' := W.map back.toHom
  have hShift (p : ℤ × ℤ) : e.symm p = (p.1 - (n - m), p.2) := by
    change (p.1 - (n - m), p.2 - 0) = _
    rw [sub_zero]
  let target : Set (ℤ × ℤ) := {t | 0 ≤ t.1 ∧ t.1 ≤ 2 * m - n ∧ 0 ≤ t.2 ∧ t.2 ≤ 2 * n}
  have hW' (t : ℤ × ℤ) (ht : t ∈ W'.support) : t ∈ target := by
    rw [show W'.support = W.support.map back.toHom from W.support_map back.toHom] at ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    have hv' := hW v hv
    change e.symm v ∈ target
    rw [hShift]
    exact ⟨by dsimp; omega, by dsimp; omega, hv'.2.2⟩
  have hStart : (e.symm (f z)).1 = 0 := by
    rw [hShift, hF]
    dsimp
    omega
  have hFinish : (e.symm rightStart).1 = 2 * m - n := by
    rw [hShift]
    dsimp
    omega
  change harrisGluePull e ω ∈ harrisOpenRectangleCrossing (2 * m - n) (2 * n)
  exact ⟨e.symm (f z), hW' _ W'.start_mem_support, hStart, e.symm rightStart,
    hW' _ W'.end_mem_support, hFinish, glue_mask_reachable W' hW'⟩

end Coelestis.CriticalPhenomena
