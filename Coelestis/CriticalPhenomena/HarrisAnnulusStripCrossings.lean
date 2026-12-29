import Coelestis.CriticalPhenomena.BurtonKeaneTrifurcation
import Coelestis.CriticalPhenomena.HarrisRectangleWalkIntersection
import Coelestis.CriticalPhenomena.HarrisDualWalkEnclosure
import Mathlib.Tactic

/-!
# CP-122 · Annular enclosure from four dual-open strip crossings

On the square lattice, four dual-open walks crossing the full length of their
respective strips in a square annulus force a finite closed primal boundary
around the origin. At each corner, trim the two walks to the common rectangle
and use the rectangle intersection theorem. Join the four shared vertices
along the original walks and apply the dual enclosure theorem.

The four crossings are hypotheses. Their probabilities and an RSW bound are
outside this deterministic statement. See Bollobás and Riordan,
arXiv:math/0410359, Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

private theorem walk_prefix_at_integer_level {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (f : V → ℤ)
    (hStep : ∀ {p q}, G.Adj p q → |f p - f q| ≤ 1)
    {b : ℤ} (hu : f u ≤ b) (hv : b ≤ f v) :
    ∃ w, f w = b ∧ ∃ W : G.Walk u w,
      W.support ⊆ P.support ∧ ∀ x ∈ W.support, f x ≤ b := by
  by_cases heq : f u = b
  · refine ⟨u, heq, Walk.nil, ?_, ?_⟩
    · simp
    · simpa using hu
  have hout : u ∉ {x | b ≤ f x} := by
    change ¬ b ≤ f u
    omega
  obtain ⟨p, w, hw, hpw, hedge, R, hAvoid, hSub, _⟩ :=
    bk_walk_first_hit (S := {x | b ≤ f x}) P hout hv
  have hp := hAvoid p R.end_mem_support
  change ¬ b ≤ f p at hp
  change b ≤ f w at hw
  have hStepPW := hStep hpw
  rw [abs_le] at hStepPW
  have hwEq : f w = b := by omega
  refine ⟨w, hwEq, R.append hpw.toWalk, ?_, ?_⟩
  · intro x hx
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · exact hSub x hx
    · have hx' : x = p ∨ x = w := by simpa [SimpleGraph.Adj.toWalk] using hx
      rcases hx' with hxp | hxw
      · rw [hxp]
        exact hSub p R.end_mem_support
      · rw [hxw]
        exact P.snd_mem_support_of_mem_edges hedge
  · intro x hx
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · have hx' := hAvoid x hx
      change ¬ b ≤ f x at hx'
      omega
    · have hx' : x = p ∨ x = w := by simpa [SimpleGraph.Adj.toWalk] using hx
      rcases hx' with rfl | rfl <;> omega

private theorem walk_between_integer_levels {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (f : V → ℤ)
    (hStep : ∀ {p q}, G.Adj p q → |f p - f q| ≤ 1)
    {a b : ℤ} (hu : f u ≤ a) (hab : a ≤ b) (hv : b ≤ f v) :
    ∃ l r, f l = a ∧ f r = b ∧ ∃ W : G.Walk l r,
      W.support ⊆ P.support ∧ ∀ x ∈ W.support, a ≤ f x ∧ f x ≤ b := by
  obtain ⟨r, hr, R, hRSub, hRBound⟩ :=
    walk_prefix_at_integer_level P f hStep (hu.trans hab) hv
  have hNegStep : ∀ {p q}, G.Adj p q → |(-f p) - (-f q)| ≤ 1 := by
    intro p q hpq
    have h := hStep hpq
    rw [abs_le] at h ⊢
    omega
  obtain ⟨l, hl, W, hWSub, hWBound⟩ := walk_prefix_at_integer_level
    R.reverse (fun x ↦ -f x) hNegStep (b := -a) (by omega) (by omega)
  have hWMem {x : V} (hx : x ∈ W.reverse.support) : x ∈ R.support := by
    rw [Walk.support_reverse, List.mem_reverse] at hx
    have hx' := hWSub hx
    simpa only [Walk.support_reverse, List.mem_reverse] using hx'
  refine ⟨l, r, by omega, hr, W.reverse, fun x hx ↦ hRSub (hWMem hx), ?_⟩
  intro x hx
  have hUpper := hRBound x (hWMem hx)
  rw [Walk.support_reverse, List.mem_reverse] at hx
  have hLower := hWBound x hx
  omega

private theorem grid_fst_step {p q : ℤ × ℤ} (hpq : gridGraphZ2.Adj p q) :
    |p.1 - q.1| ≤ 1 := by
  rw [abs_le]
  rcases grid_adj_cases hpq with rfl | rfl | rfl | rfl <;> dsimp <;> omega

private theorem grid_snd_step {p q : ℤ × ℤ} (hpq : gridGraphZ2.Adj p q) :
    |p.2 - q.2| ≤ 1 := by
  rw [abs_le]
  rcases grid_adj_cases hpq with rfl | rfl | rfl | rfl <;> dsimp <;> omega

/-- Perpendicular walks crossing the overlap of two strips share a lattice vertex.
The walks may extend farther along their respective strips. -/
theorem harris_strip_walks_share_vertex (a b c d : ℤ)
    {G : SimpleGraph (ℤ × ℤ)} (hG : G ≤ gridGraphZ2)
    {u v z w : ℤ × ℤ} (P : G.Walk u v) (Q : G.Walk z w)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hu : u.1 ≤ a) (hv : b ≤ v.1) (hz : z.2 ≤ c) (hw : d ≤ w.2)
    (hP : ∀ x ∈ P.support, c ≤ x.2 ∧ x.2 ≤ d)
    (hQ : ∀ x ∈ Q.support, a ≤ x.1 ∧ x.1 ≤ b) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  obtain ⟨l, r, hl, hr, P', hPSub, hPBound⟩ :=
    walk_between_integer_levels P Prod.fst (fun h ↦ grid_fst_step (hG h)) hu hab hv
  obtain ⟨s, t, hs, ht, Q', hQSub, hQBound⟩ :=
    walk_between_integer_levels Q Prod.snd (fun h ↦ grid_snd_step (hG h)) hz hcd hw
  obtain ⟨x, hxP, hxQ⟩ := harris_rectangle_walks_share_vertex a b c d
    (P'.mapLe hG) (Q'.mapLe hG) hl hr hs ht
    (by
      intro x hx
      rw [Walk.support_mapLe_eq_support] at hx
      exact ⟨(hPBound x hx).1, (hPBound x hx).2, hP x (hPSub hx)⟩)
    (by
      intro x hx
      rw [Walk.support_mapLe_eq_support] at hx
      exact ⟨(hQ x (hQSub hx)).1, (hQ x (hQSub hx)).2, hQBound x hx⟩)
  rw [Walk.support_mapLe_eq_support] at hxP hxQ
  exact ⟨x, hPSub hxP, hQSub hxQ⟩

private theorem walk_join_support_vertices {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v x y : V} (P : G.Walk u v)
    (hx : x ∈ P.support) (hy : y ∈ P.support) :
    ∃ W : G.Walk x y, W.support ⊆ P.support := by
  refine ⟨(P.takeUntil x hx).reverse.append (P.takeUntil y hy), ?_⟩
  intro w hw
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
  exact hw.elim (fun hwx ↦ P.support_takeUntil_subset_support hx hwx)
    (fun hwy ↦ P.support_takeUntil_subset_support hy hwy)

/-- Four dual-open crossings of the square annulus strips force a finite set
containing the origin with closed primal edge boundary. -/
theorem harris_finite_closed_boundary_of_dual_strip_crossings {ω : HarrisConfig}
    (R r : ℤ) (hr : 0 < r) (hrR : r ≤ R)
    {l₀ l₁ b₀ b₁ e₀ e₁ t₀ t₁ : ℤ × ℤ}
    (left : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk l₀ l₁)
    (bottom : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk b₀ b₁)
    (right : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk e₀ e₁)
    (top : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk t₀ t₁)
    (hl₀ : l₀.2 = -R) (hl₁ : l₁.2 = R) (hb₀ : b₀.1 = -R) (hb₁ : b₁.1 = R)
    (he₀ : e₀.2 = -R) (he₁ : e₁.2 = R) (ht₀ : t₀.1 = -R) (ht₁ : t₁.1 = R)
    (hLeft : ∀ x ∈ left.support, -R ≤ x.1 ∧ x.1 ≤ -r)
    (hBottom : ∀ x ∈ bottom.support, -R ≤ x.2 ∧ x.2 ≤ -r)
    (hRight : ∀ x ∈ right.support, r ≤ x.1 ∧ x.1 ≤ R)
    (hTop : ∀ x ∈ top.support, r ≤ x.2 ∧ x.2 ≤ R) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ (0, 0) ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false := by
  have hG : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)) ≤ gridGraphZ2 :=
    gridGraphZ2.bondOpenGraph_le _
  obtain ⟨sw, hSWB, hSWL⟩ := harris_strip_walks_share_vertex (-R) (-r) (-R) (-r)
    hG bottom left (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hBottom hLeft
  obtain ⟨se, hSEB, hSER⟩ := harris_strip_walks_share_vertex r R (-R) (-r)
    hG bottom right hrR (by omega) (by omega) (by omega) (by omega) (by omega)
    hBottom hRight
  obtain ⟨ne, hNET, hNER⟩ := harris_strip_walks_share_vertex r R r R
    hG top right hrR hrR (by omega) (by omega) (by omega) (by omega) hTop hRight
  obtain ⟨nw, hNWT, hNWL⟩ := harris_strip_walks_share_vertex (-R) (-r) r R
    hG top left (by omega) hrR (by omega) (by omega) (by omega) (by omega) hTop hLeft
  obtain ⟨L, hL⟩ := walk_join_support_vertices left hNWL hSWL
  obtain ⟨B, hB⟩ := walk_join_support_vertices bottom hSWB hSEB
  obtain ⟨E, hE⟩ := walk_join_support_vertices right hSER hNER
  obtain ⟨T, hT⟩ := walk_join_support_vertices top hNET hNWT
  refine harris_finite_closed_boundary_of_dual_side_walks L B E T ?_ ?_ ?_ ?_
  · intro x hx
    have := (hLeft x (hL hx)).2
    omega
  · intro x hx
    have := (hBottom x (hB hx)).2
    omega
  · intro x hx
    have := (hRight x (hE hx)).1
    omega
  · intro x hx
    have := (hTop x (hT hx)).1
    omega

end Coelestis.CriticalPhenomena
