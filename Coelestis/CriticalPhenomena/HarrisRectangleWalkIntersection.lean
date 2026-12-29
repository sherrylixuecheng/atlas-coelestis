import Coelestis.CriticalPhenomena.HarrisPlanarSeparation
import Mathlib.Tactic

/-!
# CP-43 · Intersection of perpendicular walks in one lattice rectangle

A left-to-right walk and a bottom-to-top walk of the square grid, both
confined to the same closed integer rectangle, share a vertex. Extend the
first walk one step to the right and the second walk one step down, so their
endpoints have the offsets needed for the primal–dual crossing identity.
The three exterior ray parities vanish, and the parity on the right is one.
A primal–dual crossing shares a vertex when the two steps are indexed in
the common integer grid. This vertex belongs to both original walks, since
the two added vertices lie outside the rectangle in different coordinates.

This is a deterministic ingredient for the corner geometry of the
Bollobás–Riordan annulus argument. See arXiv:math/0410359, Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

private theorem crossing_common_integer_vertex {p q s t : ℤ × ℤ}
    (h : DualCross p q s t) : p = s ∨ p = t ∨ q = s ∨ q = t := by
  unfold DualCross at h
  rcases h with ⟨hY, hX, hDual, hPrim⟩ | ⟨hX, hY, hDual, hPrim⟩
  · rcases hDual with ⟨_, ht⟩ | ⟨_, hs⟩ <;>
      rcases hPrim with ⟨hp, _⟩ | ⟨hq, _⟩
    · exact Or.inr (Or.inl (Prod.ext ht (hp.trans hY)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext (hX.symm.trans ht) (hq.trans hY))))
    · exact Or.inl (Prod.ext hs hp)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext (hX.symm.trans hs) hq)))
  · rcases hDual with ⟨_, ht⟩ | ⟨_, hs⟩ <;>
      rcases hPrim with ⟨hp, _⟩ | ⟨hq, _⟩
    · exact Or.inr (Or.inl (Prod.ext (hp.trans hX) ht))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext (hq.trans hX) (hY.symm.trans ht))))
    · exact Or.inl (Prod.ext hp hs)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hq (hY.symm.trans hs))))

private theorem leftRayIndex_all_columns {s t x : ℤ × ℤ} (Q : gridGraphZ2.Walk s t)
    (hX : ∀ y ∈ Q.support, y.1 + 1 ≤ x.1) :
    leftRayIndex Q x = zInd (s.2 < x.2) + zInd (t.2 < x.2) := by
  let f (y : ℤ × ℤ) := zInd (y.2 < x.2)
  have hDart : ∀ d ∈ Q.darts, zInd (LeftRayCross d.fst d.snd x) =
      f d.fst + f d.snd := by
    intro d hd
    have hx := hX _ (Q.dart_fst_mem_support_of_mem_darts hd)
    have hdGrid := d.adj
    generalize d.fst = p at hx hdGrid ⊢
    generalize d.snd = q at hdGrid ⊢
    have hRay : LeftRayCross p q x ↔
        (p.2 < x.2 ∧ ¬ q.2 < x.2) ∨ (q.2 < x.2 ∧ ¬ p.2 < x.2) := by
      obtain ⟨px, py⟩ := p
      rcases grid_adj_cases hdGrid with rfl | rfl | rfl | rfl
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
          · exact ⟨rfl, hx, Or.inl ⟨by omega, by omega⟩⟩
          · omega
      · unfold LeftRayCross
        constructor
        · rintro ⟨_, _, ⟨hy, hz⟩ | ⟨_, hy⟩⟩
          · omega
          · exact Or.inr ⟨by omega, by omega⟩
        · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩)
          · omega
          · exact ⟨rfl, hx, Or.inr ⟨by omega, by omega⟩⟩
    by_cases hp : p.2 < x.2 <;> by_cases hq : q.2 < x.2 <;>
      simp [zInd, f, hRay, hp, hq, zmod2_add_self]
  rw [leftRayIndex, dartSum_congr (g := fun p q => f p + f q) Q hDart, dartSum_telescope]

/-- Any perpendicular lattice crossings of the same closed rectangle intersect at a vertex.
The first walk starts at the left side, and the second at the bottom side. -/
theorem harris_rectangle_walks_share_vertex (a b c d : ℤ)
    {u v z w : ℤ × ℤ} (P : gridGraphZ2.Walk u v) (Q : gridGraphZ2.Walk z w)
    (hu : u.1 = a) (hv : v.1 = b) (hz : z.2 = c) (hw : w.2 = d)
    (hP : ∀ x ∈ P.support, a ≤ x.1 ∧ x.1 ≤ b ∧ c ≤ x.2 ∧ x.2 ≤ d)
    (hQ : ∀ x ∈ Q.support, a ≤ x.1 ∧ x.1 ≤ b ∧ c ≤ x.2 ∧ x.2 ≤ d) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  let r : ℤ × ℤ := (b + 1, v.2)
  let bot : ℤ × ℤ := (z.1, c - 1)
  have hR : gridGraphZ2.Adj v r := by
    rw [gridGraphZ2_adj]
    simp [r, hv]
  have hBot : gridGraphZ2.Adj bot z := by
    rw [gridGraphZ2_adj]
    simp [bot, hz]
  let P' := P.append (Walk.cons hR Walk.nil)
  let Q' := Walk.cons hBot Q
  have hPSupport (x : ℤ × ℤ) (hx : x ∈ P'.support) : x ∈ P.support ∨ x = r := by
    change x ∈ (P.append (Walk.cons hR Walk.nil)).support at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · exact Or.inl h
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h
      · exact Or.inl P.end_mem_support
      · exact Or.inr h
  have hQSupport (x : ℤ × ℤ) (hx : x ∈ Q'.support) : x = bot ∨ x ∈ Q.support := by
    change x ∈ (Walk.cons hBot Q).support at hx
    exact List.mem_cons.mp hx
  have hPY (x : ℤ × ℤ) (hx : x ∈ P'.support) : c ≤ x.2 ∧ x.2 ≤ d := by
    rcases hPSupport x hx with h | rfl
    · exact (hP _ h).2.2
    · exact (hP _ P.end_mem_support).2.2
  have hQX (x : ℤ × ℤ) (hx : x ∈ Q'.support) : a ≤ x.1 ∧ x.1 ≤ b := by
    rcases hQSupport x hx with rfl | h
    · exact ⟨(hQ _ Q.start_mem_support).1, (hQ _ Q.start_mem_support).2.1⟩
    · exact ⟨(hQ _ h).1, (hQ _ h).2.1⟩
  have hBottomIndex : rayIndex P' bot = 0 := by
    apply dartSum_eq_zero
    intro e he
    have h1 := hPY _ (P'.dart_fst_mem_support_of_mem_darts he)
    have h2 := hPY _ (P'.dart_snd_mem_support_of_mem_darts he)
    have hn : ¬ RayCross e.fst e.snd bot := by
      unfold RayCross bot
      omega
    simp only [zInd, hn, ite_false]
  have hTopIndex : rayIndex P' w = 0 := by
    apply dartSum_eq_zero
    intro e he
    have h1 := hPY _ (P'.dart_fst_mem_support_of_mem_darts he)
    have h2 := hPY _ (P'.dart_snd_mem_support_of_mem_darts he)
    have hn : ¬ RayCross e.fst e.snd w := by
      unfold RayCross
      omega
    simp only [zInd, hn, ite_false]
  have hLeftIndex : leftRayIndex Q' u = 0 := by
    apply dartSum_eq_zero
    intro e he
    have h1 := hQX _ (Q'.dart_fst_mem_support_of_mem_darts he)
    have hn : ¬ LeftRayCross e.fst e.snd u := by
      unfold LeftRayCross
      omega
    simp only [zInd, hn, ite_false]
  have hRightIndex : leftRayIndex Q' r = 1 := by
    rw [leftRayIndex_all_columns Q' (fun y hy => by
      have := (hQX _ hy).2
      unfold r
      omega)]
    have hV := (hP _ P.end_mem_support).2.2
    have hlow : bot.2 < r.2 := by dsimp [bot, r]; omega
    have hhigh : ¬ w.2 < r.2 := by dsimp [r]; omega
    simp [zInd, hlow, hhigh]
  have hParity := rayIndex_add_crossNum le_rfl le_rfl P' Q'
  rw [hBottomIndex, hTopIndex, hLeftIndex, hRightIndex, zero_add, zero_add] at hParity
  by_contra! hNo
  have hNoCross : crossNum P' Q' = 0 := by
    refine crossNum_eq_zero P' Q' fun e he e' he' hCross => ?_
    have hPrimal (y : ℤ × ℤ) (hy : y ∈ P'.support) (hy' : y ∈ Q'.support) : False := by
      rcases hQSupport y hy' with rfl | hq
      · have hBotLower := (hPY bot hy).1
        dsimp [bot] at hBotLower
        omega
      · rcases hPSupport y hy with hp | rfl
        · exact hNo y hp hq
        · have hRightBound := (hQX r hy').2
          dsimp [r] at hRightBound
          omega
    have hpf := P'.dart_fst_mem_support_of_mem_darts he
    have hps := P'.dart_snd_mem_support_of_mem_darts he
    have hqf := Q'.dart_fst_mem_support_of_mem_darts he'
    have hqs := Q'.dart_snd_mem_support_of_mem_darts he'
    rcases crossing_common_integer_vertex hCross with h | h | h | h
    · exact hPrimal e.fst hpf (h.symm ▸ hqf)
    · exact hPrimal e.fst hpf (h.symm ▸ hqs)
    · exact hPrimal e.snd hps (h.symm ▸ hqf)
    · exact hPrimal e.snd hps (h.symm ▸ hqs)
  rw [hNoCross] at hParity
  exact zero_ne_one hParity

end Coelestis.CriticalPhenomena
