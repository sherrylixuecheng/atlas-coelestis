import Coelestis.CriticalPhenomena.HarrisPlanarSeparation
import Mathlib.Tactic

/-!
# CP-43 · An odd dual circuit closes a finite primal boundary

In the dual coordinates of the square lattice, a dual vertex `(a,b)` sits at
`(a+1/2,b+1/2)` and a dual-open bond crosses a closed primal bond.
A closed dual walk of odd left-ray index confines the distinguished primal
site to the finite set of sites with odd index. A primal edge leaving that
set must be closed, by the existing mod-two crossing identity.

Four already-joined dual-open side walks give such an index about the origin:
the left side contributes one as it goes from nonnegative to negative dual
height, and the bottom, right and top sides contribute zero. The existence of
the four rectangular crossings and their corner intersections are separate.
See Bollobás and Riordan, arXiv:math/0410359, Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

/-- A dual-open closed walk of odd ray index at a primal vertex encloses that vertex
in a finite set whose entire primal edge boundary is closed. -/
theorem harris_finite_closed_boundary_of_odd_dual_walk {ω : HarrisConfig}
    {z x : ℤ × ℤ} (D : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk z z)
    (hx : leftRayIndex D x = 1) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ x ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false := by
  let S : Set (ℤ × ℤ) := {p | leftRayIndex D p = 1}
  have hD : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)) ≤ gridGraphZ2 :=
    gridGraphZ2.bondOpenGraph_le _
  have hG : (gridGraphZ2.bondOpenGraph ω) ≤ gridGraphZ2 := gridGraphZ2.bondOpenGraph_le _
  obtain ⟨R, hR⟩ := exists_squareBox_bound D.support
  have hSub : S ⊆ squareBox R := by
    intro y hy
    by_contra hout
    change leftRayIndex D y = 1 at hy
    rw [leftRayIndex_closed_far hD D hR hout] at hy
    exact zero_ne_one hy
  refine ⟨S, (squareBox_finite R).subset hSub, hx, ?_⟩
  intro e he
  obtain ⟨p, q, hpq, hp, hq⟩ := mem_primalEdgeBoundary.mp he
  change leftRayIndex D p = 1 at hp
  change leftRayIndex D q ≠ 1 at hq
  cases heOpen : ω e with
  | false => rfl
  | true =>
    have hadj : gridGraphZ2.Adj p q := gridGraphZ2.mem_edgeSet.mp (hpq ▸ e.property)
    have hopen : (gridGraphZ2.bondOpenGraph ω).Adj p q := by
      refine (gridGraphZ2.bondOpenGraph_adj ω p q).2 ⟨hadj, ?_⟩
      have hEdge : e = ⟨s(p, q), gridGraphZ2.mem_edgeSet.mpr hadj⟩ := Subtype.ext hpq
      rwa [← hEdge]
    let P : (gridGraphZ2.bondOpenGraph ω).Walk p q := Walk.cons hopen Walk.nil
    have hCross : crossNum P D = 0 :=
      crossNum_eq_zero P D fun d _ d' _ => not_dualCross_of_open d.adj d'.adj
    have h := rayIndex_add_crossNum hG hD P D
    rw [add_assoc, hCross, add_zero, zmod2_add_self, hp] at h
    apply_fun (fun a : ZMod 2 => 1 + a) at h
    exfalso
    apply hq
    simpa only [← add_assoc, zmod2_add_self, zero_add, add_zero] using h.symm

/-- Four connected dual-open side walks around the origin enclose it in a finite set
with closed primal edge boundary. The walks are listed counterclockwise, starting
at the upper left dual vertex. -/
theorem harris_finite_closed_boundary_of_dual_side_walks {ω : HarrisConfig}
    {nw sw se ne : ℤ × ℤ}
    (left : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk nw sw)
    (bottom : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk sw se)
    (right : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk se ne)
    (top : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk ne nw)
    (hLeft : ∀ p ∈ left.support, p.1 < 0)
    (hBottom : ∀ p ∈ bottom.support, p.2 < 0)
    (hRight : ∀ p ∈ right.support, 0 ≤ p.1)
    (hTop : ∀ p ∈ top.support, 0 ≤ p.2) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ (0, 0) ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false := by
  let D := ((left.append bottom).append right).append top
  apply harris_finite_closed_boundary_of_odd_dual_walk D
  have hD : gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω) ≤ gridGraphZ2 :=
    gridGraphZ2.bondOpenGraph_le _
  have hLeftIndex : leftRayIndex left (0, 0) = 1 := by
    let f (p : ℤ × ℤ) := zInd (p.2 < 0)
    have hDart : ∀ d ∈ left.darts, zInd (LeftRayCross d.fst d.snd (0, 0)) =
        f d.fst + f d.snd := by
      intro d hd
      have hx := hLeft _ (left.dart_fst_mem_support_of_mem_darts hd)
      have hx' := hLeft _ (left.dart_snd_mem_support_of_mem_darts hd)
      have hGrid := hD d.adj
      generalize d.fst = p at hGrid hx ⊢
      generalize d.snd = q at hGrid hx' ⊢
      have hRay : LeftRayCross p q (0, 0) ↔
          (p.2 < 0 ∧ ¬ q.2 < 0) ∨ (q.2 < 0 ∧ ¬ p.2 < 0) := by
        obtain ⟨px, py⟩ := p
        rcases grid_adj_cases hGrid with rfl | rfl | rfl | rfl
        · unfold LeftRayCross
          omega
        · unfold LeftRayCross
          omega
        · unfold LeftRayCross
          constructor
          · rintro ⟨_, _, ⟨hy, _⟩ | ⟨hy, hz⟩⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · omega
          · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩)
            · exact ⟨rfl, by omega, Or.inl ⟨by omega, by omega⟩⟩
            · omega
        · unfold LeftRayCross
          constructor
          · rintro ⟨_, _, ⟨hy, hz⟩ | ⟨_, hy⟩⟩
            · omega
            · exact Or.inr ⟨by omega, by omega⟩
          · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩)
            · omega
            · exact ⟨rfl, by omega, Or.inr ⟨by omega, by omega⟩⟩
      by_cases hp : p.2 < 0 <;> by_cases hq : q.2 < 0 <;>
        simp [zInd, f, hRay, hp, hq, zmod2_add_self]
    rw [leftRayIndex, dartSum_congr (g := fun p q => f p + f q) left hDart,
      dartSum_telescope]
    have hsw : sw.2 < 0 := hBottom _ bottom.start_mem_support
    have hnw : ¬ nw.2 < 0 := not_lt.mpr (hTop _ top.end_mem_support)
    simp [f, zInd, hsw, hnw]
  have hBottomIndex : leftRayIndex bottom (0, 0) = 0 := by
    apply dartSum_eq_zero
    intro d hd
    have hy := hBottom _ (bottom.dart_fst_mem_support_of_mem_darts hd)
    have hy' := hBottom _ (bottom.dart_snd_mem_support_of_mem_darts hd)
    have hn : ¬ LeftRayCross d.fst d.snd (0, 0) := by
      unfold LeftRayCross
      omega
    simp only [zInd, hn, ite_false]
  have hRightIndex : leftRayIndex right (0, 0) = 0 := by
    apply dartSum_eq_zero
    intro d hd
    have hx := hRight _ (right.dart_fst_mem_support_of_mem_darts hd)
    have hn : ¬ LeftRayCross d.fst d.snd (0, 0) := by
      unfold LeftRayCross
      omega
    simp only [zInd, hn, ite_false]
  have hTopIndex : leftRayIndex top (0, 0) = 0 := by
    apply dartSum_eq_zero
    intro d hd
    have hy := hTop _ (top.dart_fst_mem_support_of_mem_darts hd)
    have hy' := hTop _ (top.dart_snd_mem_support_of_mem_darts hd)
    have hn : ¬ LeftRayCross d.fst d.snd (0, 0) := by
      unfold LeftRayCross
      omega
    simp only [zInd, hn, ite_false]
  have hAppend {v w y : ℤ × ℤ}
      (P : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk v w)
      (Q : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk w y) :
      leftRayIndex (P.append Q) (0, 0) = leftRayIndex P (0, 0) + leftRayIndex Q (0, 0) :=
    dartSum_append _ P Q
  simp only [D, hAppend, hLeftIndex, hBottomIndex, hRightIndex, hTopIndex, add_zero]

end Coelestis.CriticalPhenomena
