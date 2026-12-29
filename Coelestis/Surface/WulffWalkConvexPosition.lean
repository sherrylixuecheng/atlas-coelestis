import Coelestis.Surface.WulffBodyEqualityIff
import Mathlib.Analysis.Convex.Measure

/-!
# SF-09 · Equality in the rearrangement inequality: convex position and the hull form

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffWalkRearrangement`: admissible
facet directions `dᵢ = (cos φᵢ, sin φᵢ)` listed in `T`, and a closed polygonal walk `L = [(ψₖ, ℓₖ)]`
with `ℓₖ ≥ 0` whose edges point in facet directions, with total length `xᵢ` in direction `dᵢ`.
The rearrangement inequality (`wulff_walk_area_le`) says that the shoelace sum `S(L)` (twice the signed area)
is at most the shoelace sum `Q(x)` of the convex polygon with edge lengths `xᵢ`. This module
studies walks attaining equality `S(L) = Q(x)`, and the equality case of the Wulff inequality.

**Results.**
* `wulffWalkVerts v L`: the vertex list `v, v + e₀, v + e₀ + e₁, …` of the walk started at `v`
  (it ends with `v + ∑ eₖ`, which is `v` again for a closed walk).
* `wulff_walk_eq_convex_position`: if `S(L) = Q(x)`, every three vertices taken in walk order turn
  weakly to the left: for every sublist `[p, q, r]` of the vertex list, `(q − p) × (r − q) ≥ 0`
  (the vertex sequence is in weakly convex position, traversed counterclockwise).
* `wulff_walk_eq_support_line` (helper): if `S(L) = Q(x)`, every edge of positive length lies on a
  supporting line of the vertex set.
* `wulff_walk_eq_hull_energy`: if `S(L) = Q(x)`, the anisotropic energy of `L` measured with the
  support function of its own vertex hull `K` equals `S(L)`: `∑ₖ ℓₖ h_K(nₖ) = S(L)`.
* `wulff_walk_eq_hull_polygon`: if `S(L) = Q(x) > 0`, `K` is the vertex hull of an admissible convex
  closed polygon `T'` of positive area whose edge length in each of its facet directions is the
  total length of `L` in that direction.
* `wulff_body_volume_energy_eq_hull`: the equality case of the Lebesgue-area Wulff inequality
  (`wulff_body_volume_energy_eq`/SF-09.13) with the hull of `L` described: `W` is a polygon `T`, the per-direction
  lengths of `L` are `k yᵢ`, and the vertex hull of `L` is the polygon `T'` with those lengths.

**Assumptions.** As in `wulff_walk_area_le`: `T` admissible, `ℓₖ ≥ 0`, edges in facet directions, per-direction
lengths `xᵢ`, `L` closed; plus `S(L) = Q(x)`; positivity `S(L) > 0` only for the hull statements.
Positivity is needed there: a walk going back and forth along one line has `S = Q = 0`, but its
hull can be shorter than the segment of length `xᵢ`.

**Not covered.** The polygon `T'` is produced by the circumscription of `wulff_body_circumscribed` and is not
identified with the list `T` itself: that two admissible convex polygons with the same edge length
in every direction have translated vertex hulls (zero-length edges, the choice of angle
representatives and the cyclic starting point being irrelevant) is not proved here. With it, the
hull form reads `convexHull(vertices of L) = c + convexHull(vertices of the x-polygon of T)`, and
in the Wulff setting `convexHull(vertices of L) = c + k • W`.

**Proof sketch.** (1) For a split `L = A ++ B ++ C ++ D`, the walk `A ++ C ++ B ++ D` has the same
edges, so `wulff_walk_area_le` bounds its shoelace sum by `Q(x) = S(L)`; the exchange changes the shoelace sum by
exactly `−2 (∑B) × (∑C)`, hence `(∑B) × (∑C) ≥ 0`. A sublist `[p, q, r]` of the vertex list is such
a split with `q − p = ∑B`, `r − q = ∑C`. (2) Taking `B` or `C` to be one edge gives the supporting
lines, and a linear functional is maximised over a convex hull at a generating point, so
`h_K(nₖ) = ⟨vₖ, nₖ⟩` and `S(L) = ∑ₖ ⟨vₖ, ℓₖ nₖ⟩ = ∑ₖ ℓₖ h_K(nₖ)`. (3) Seen from the first vertex the
later vertices turn weakly left, so the fan triangles `(v₀, vⱼ, vⱼ₊₁)` lie on alternate sides of the
rays `v₀vⱼ` (null lines) and `|K| ≥ ∑ⱼ (vⱼ − v₀) × (vⱼ₊₁ − v₀)/2 = S(L)/2 > 0`; so `K` has an interior
point `c`. For `W = K − c`, SF-09.12 with `E_W(L) = S(L)` gives `S(L) · 2|W| ≤ S(L)²`, i.e.
`2|W| ≤ S(L)`; hence `2|W| = S(L)`, equality holds in SF-09.12, and SF-09.13 and `wulff_polygon_volume_eq` give
`W = convexHull(vertices of T')`, `S(L) = k² Q(y') = Q(y')`, so `k = 1`. (4) In the Wulff setting the
per-direction lengths `k yᵢ` of SF-09.13 and `S(L) = k² Q(y) = Q(k y)` put `L` in the situation of (3).

Catalogue: SF-09 (numbering proposed after SF-09.13).
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

/-- Vertices `v, v + e₀, v + e₀ + e₁, …, v + ∑ eₖ` of the walk `L` started at `v`. -/
noncomputable def wulffWalkVerts : ℝ × ℝ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | v, [] => [v]
  | v, e :: L => v :: wulffWalkVerts (v + wulffWalkVec e) L

/-! ### Sums and shoelace sums along concatenation -/

private theorem wcp_sum_nil : wulffWalkSum [] = 0 := by simp [wulffWalkSum, wulffWalkEdges]

private theorem wcp_sum_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkSum (e :: L) = wulffWalkVec e + wulffWalkSum L := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wcp_sum_append (A B : List (ℝ × ℝ)) :
    wulffWalkSum (A ++ B) = wulffWalkSum A + wulffWalkSum B := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wcp_sh_append (w : ℝ × ℝ) (E F : List (ℝ × ℝ)) :
    wulffPolyShoelace w (E ++ F) = wulffPolyShoelace w E + wulffPolyShoelace (w + E.sum) F := by
  induction E generalizing w with
  | nil => simp [wulffPolyShoelace]
  | cons e E ih =>
    rw [List.cons_append, wulffPolyShoelace, wulffPolyShoelace, ih, List.sum_cons,
      ← add_assoc w e E.sum]
    ring

private theorem wcp_sh_shift (w c : ℝ × ℝ) (E : List (ℝ × ℝ)) :
    wulffPolyShoelace (w + c) E = wulffPolyShoelace w E + wulffPolyCross c E.sum := by
  induction E generalizing w with
  | nil => simp [wulffPolyShoelace, wulffPolyCross]
  | cons e E ih =>
    rw [wulffPolyShoelace, wulffPolyShoelace, show w + c + e = (w + e) + c by abel, ih,
      List.sum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring

/-! ### Exchanging two consecutive blocks -/

/-- In an equality walk, any two consecutive blocks `B`, `C` satisfy `(∑B) × (∑C) ≥ 0`. -/
private theorem wcp_block (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (A B C D : List (ℝ × ℝ)) (hsplit : L = A ++ (B ++ (C ++ D))) :
    0 ≤ wulffPolyCross (wulffWalkSum B) (wulffWalkSum C) := by
  subst hsplit
  have hp : (A ++ (C ++ (B ++ D))).Perm (A ++ (B ++ (C ++ D))) := by
    refine List.Perm.append_left A ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right D
  have hL' : ∀ e ∈ A ++ (C ++ (B ++ D)), 0 ≤ e.2 := fun e he => hL e (hp.subset he)
  have hdir' : ∀ e ∈ A ++ (C ++ (B ++ D)), ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1 :=
    fun e he => hdir e (hp.subset he)
  have hlen' : ∀ t ∈ T, wulffWalkLength (A ++ (C ++ (B ++ D))) t.1 = t.2.1 := by
    intro t ht
    rw [← hlen t ht]
    unfold wulffWalkLength
    exact (hp.map _).sum_eq
  have hclosed' : wulffWalkSum (A ++ (C ++ (B ++ D))) = 0 := by
    rw [← hclosed]
    unfold wulffWalkSum wulffWalkEdges
    exact (hp.map _).sum_eq
  have hle := (wulff_walk_area_le v v' T _ hA hL' hdir' hlen' hclosed').2
  rw [← hEq] at hle
  have key : ∀ (w : ℝ × ℝ) (EB EC ED : List (ℝ × ℝ)),
      wulffPolyShoelace w (EC ++ (EB ++ ED)) =
        wulffPolyShoelace w (EB ++ (EC ++ ED)) - 2 * wulffPolyCross EB.sum EC.sum := by
    intro w EB EC ED
    rw [wcp_sh_append, wcp_sh_append, wcp_sh_append, wcp_sh_append, wcp_sh_shift w EB.sum EC,
      wcp_sh_shift w EC.sum EB, show w + EC.sum + EB.sum = w + EB.sum + EC.sum by abel]
    simp only [wulffPolyCross]
    ring
  simp only [wulffWalkEdges, List.map_append] at hle
  rw [wcp_sh_append v (A.map wulffWalkVec) (C.map wulffWalkVec ++ _),
    wcp_sh_append v (A.map wulffWalkVec) (B.map wulffWalkVec ++ _),
    key _ (B.map wulffWalkVec) (C.map wulffWalkVec) (D.map wulffWalkVec)] at hle
  show 0 ≤ wulffPolyCross (B.map wulffWalkVec).sum (C.map wulffWalkVec).sum
  linarith

/-! ### Vertex lists -/

private theorem wcp_sublist (p : ℝ × ℝ) (rest : List (ℝ × ℝ)) : ∀ (L : List (ℝ × ℝ)) (v : ℝ × ℝ),
    (p :: rest).Sublist (wulffWalkVerts v L) →
      ∃ A B, L = A ++ B ∧ p = v + wulffWalkSum A ∧ rest.Sublist (wulffWalkVerts p B)
  | [], v, h => by
    simp only [wulffWalkVerts] at h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · exact absurd h (by simp)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      refine ⟨[], [], rfl, by simp [wcp_sum_nil], ?_⟩
      rw [List.sublist_nil.mp h]
      exact List.nil_sublist _
  | e :: L, v, h => by
    simp only [wulffWalkVerts] at h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · obtain ⟨A, B, hAB, hp, hr⟩ := wcp_sublist p rest L _ h
      refine ⟨e :: A, B, by rw [hAB]; rfl, ?_, hr⟩
      rw [hp, wcp_sum_cons, add_assoc]
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      refine ⟨[], e :: L, rfl, by simp [wcp_sum_nil], ?_⟩
      simp only [wulffWalkVerts]
      exact List.Sublist.cons _ h

private theorem wcp_mem (v u : ℝ × ℝ) (L : List (ℝ × ℝ)) (h : u ∈ wulffWalkVerts v L) :
    ∃ A B, L = A ++ B ∧ u = v + wulffWalkSum A := by
  obtain ⟨A, B, h1, h2, -⟩ := wcp_sublist u [] L v (List.singleton_sublist.mpr h)
  exact ⟨A, B, h1, h2⟩

private theorem wcp_mem_split (B : List (ℝ × ℝ)) :
    ∀ (A : List (ℝ × ℝ)) (v : ℝ × ℝ), v + wulffWalkSum A ∈ wulffWalkVerts v (A ++ B)
  | [], v => by
    cases B <;> simp [wulffWalkVerts, wcp_sum_nil]
  | a :: A, v => by
    simp only [List.cons_append, wulffWalkVerts, wcp_sum_cons, List.mem_cons]
    right
    rw [← add_assoc]
    exact wcp_mem_split B A _

/-! ### Main theorems -/

/-- **Equality in the rearrangement inequality forces convex position.** If a closed walk with
nonnegative lengths and edges in the admissible facet directions of `T` has the shoelace sum of its
convex rearrangement (equality in `wulff_walk_area_le`), then every three of its vertices, taken in walk order,
turn weakly to the left: `(q − p) × (r − q) ≥ 0` for every sublist `[p, q, r]` of the vertex list. -/
theorem wulff_walk_eq_convex_position (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T)) :
    ∀ p q r : ℝ × ℝ, [p, q, r].Sublist (wulffWalkVerts v L) →
      0 ≤ wulffPolyCross (q - p) (r - q) := by
  intro p q r h
  obtain ⟨A, B0, h1, hp, h⟩ := wcp_sublist p [q, r] L v h
  obtain ⟨B, C0, h2, hq, h⟩ := wcp_sublist q [r] B0 p h
  obtain ⟨C, D, h3, hr, -⟩ := wcp_sublist r [] C0 q h
  have hsplit : L = A ++ (B ++ (C ++ D)) := by rw [h1, h2, h3]
  have hqp : q - p = wulffWalkSum B := by rw [hq]; abel
  have hrq : r - q = wulffWalkSum C := by rw [hr]; abel
  rw [hqp, hrq]
  exact wcp_block v v' T L hA hL hdir hlen hclosed hEq A B C D hsplit

private theorem wcp_alg_after {ℓ : ℝ} (hℓ : 0 < ℓ) (w d s : ℝ × ℝ)
    (h : 0 ≤ wulffPolyCross (ℓ • d) s) :
    wulffPolyCross (w + ℓ • d + s) d ≤ wulffPolyCross w d := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
    Prod.snd_add] at h ⊢
  have e1 : ℓ * d.1 * s.2 - ℓ * d.2 * s.1 = ℓ * (d.1 * s.2 - d.2 * s.1) := by ring
  rw [e1] at h
  have h' : 0 ≤ d.1 * s.2 - d.2 * s.1 := (mul_nonneg_iff_of_pos_left hℓ).mp h
  have e2 : (w.1 + ℓ * d.1 + s.1) * d.2 - (w.2 + ℓ * d.2 + s.2) * d.1 =
      (w.1 * d.2 - w.2 * d.1) - (d.1 * s.2 - d.2 * s.1) := by ring
  rw [e2]
  linarith

private theorem wcp_alg_before {ℓ : ℝ} (hℓ : 0 < ℓ) (w d s : ℝ × ℝ)
    (h : 0 ≤ wulffPolyCross s (ℓ • d)) :
    wulffPolyCross w d ≤ wulffPolyCross (w + s) d := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
    Prod.snd_add] at h ⊢
  have e1 : s.1 * (ℓ * d.2) - s.2 * (ℓ * d.1) = ℓ * (s.1 * d.2 - s.2 * d.1) := by ring
  rw [e1] at h
  have h' : 0 ≤ s.1 * d.2 - s.2 * d.1 := (mul_nonneg_iff_of_pos_left hℓ).mp h
  have e2 : (w.1 + s.1) * d.2 - (w.2 + s.2) * d.1 =
      (w.1 * d.2 - w.2 * d.1) + (s.1 * d.2 - s.2 * d.1) := by ring
  rw [e2]
  linarith

/-- **Supporting lines of an equality walk.** Under the hypotheses of
`wulff_walk_eq_convex_position`, an edge `e` of positive length starting at the vertex
`v + ∑ A` lies on a supporting line of the vertex set: every vertex `u` has
`⟨u, n⟩ ≤ ⟨v + ∑ A, n⟩` for the outward normal `n` of `e` (`⟨p, n⟩ = p × d`). -/
theorem wulff_walk_eq_support_line (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)) (hsplit : L = A ++ e :: C)
    (he : 0 < e.2) :
    ∀ u ∈ wulffWalkVerts v L,
      wulffPolyCross u (wulffPolyDir e.1) ≤
        wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) := by
  intro u hu
  obtain ⟨A', B', hL', rfl⟩ := wcp_mem v u L hu
  have hblock := wcp_block v v' T L hA hL hdir hlen hclosed hEq
  have hvec : wulffWalkSum [e] = e.2 • wulffPolyDir e.1 := by
    rw [wcp_sum_cons, wcp_sum_nil, add_zero]
    rfl
  rw [hsplit] at hL'
  rcases List.append_eq_append_iff.mp hL' with ⟨a', hA', hC'⟩ | ⟨c', hA', hB'⟩
  · cases a' with
    | nil => exact le_of_eq (by rw [hA', List.append_nil])
    | cons x a'' =>
      rw [List.cons_append] at hC'
      obtain ⟨hx, hC⟩ := List.cons.inj hC'
      rw [← hx] at hA'
      have hb := hblock A [e] a'' B' (by simp [hsplit, hC])
      rw [hvec] at hb
      rw [hA', wcp_sum_append, wcp_sum_cons, ← add_assoc, ← add_assoc]
      show wulffPolyCross (v + wulffWalkSum A + e.2 • wulffPolyDir e.1 + wulffWalkSum a'') _ ≤ _
      exact wcp_alg_after he _ _ _ hb
  · have hb := hblock A' c' [e] C (by simp [hsplit, hA'])
    rw [hvec] at hb
    rw [hA', wcp_sum_append, ← add_assoc]
    exact wcp_alg_before he _ _ _ hb

private theorem wcp_halfplane_convex (d : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | wulffPolyCross p d ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have e : (a * x.1 + b * y.1) * d.2 - (a * x.2 + b * y.2) * d.1 =
      a * (x.1 * d.2 - x.2 * d.1) + b * (y.1 * d.2 - y.2 * d.1) := by ring
  rw [e]
  calc a * (x.1 * d.2 - x.2 * d.1) + b * (y.1 * d.2 - y.2 * d.1) ≤ a * c + b * c := by linarith
    _ = c := by rw [← add_mul, hab, one_mul]

/-- **An equality walk measured with its own vertex hull.** Under the hypotheses of
`wulff_walk_eq_convex_position`, the anisotropic energy `∑ₖ ℓₖ h_K(nₖ)` of `L` with respect to its
vertex hull `K = convexHull(vertices of L)` equals the shoelace sum `S(L)` (twice its area). -/
theorem wulff_walk_eq_hull_energy (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T)) :
    wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L =
      wulffPolyShoelace v (wulffWalkEdges L) := by
  set K := convexHull ℝ {u | u ∈ wulffWalkVerts v L}
  have hsupp : ∀ (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)), L = A ++ e :: C → 0 < e.2 →
      wulffSetSupport K e.1 = wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) := by
    intro A e C hs he
    unfold wulffSetSupport
    apply IsGreatest.csSup_eq
    refine ⟨⟨v + wulffWalkSum A, subset_convexHull ℝ _ ?_, rfl⟩, ?_⟩
    · show v + wulffWalkSum A ∈ wulffWalkVerts v L
      rw [hs]
      exact wcp_mem_split _ A v
    · rintro _ ⟨p, hp, rfl⟩
      exact convexHull_min
        (fun u hu => wulff_walk_eq_support_line v v' T L hA hL hdir hlen hclosed hEq A e C hs he
          u hu)
        (wcp_halfplane_convex _ _) hp
  have key : ∀ (C A : List (ℝ × ℝ)), L = A ++ C →
      (C.map fun e => e.2 * wulffSetSupport K e.1).sum =
        wulffPolyShoelace (v + wulffWalkSum A) (wulffWalkEdges C) := by
    intro C
    induction C with
    | nil => intro A _; simp [wulffWalkEdges, wulffPolyShoelace]
    | cons e C ih =>
      intro A hs
      have hs' : L = (A ++ [e]) ++ C := by rw [hs]; simp
      have hsum : v + wulffWalkSum (A ++ [e]) = (v + wulffWalkSum A) + wulffWalkVec e := by
        rw [wcp_sum_append, wcp_sum_cons, wcp_sum_nil, add_zero, add_assoc]
      rw [List.map_cons, List.sum_cons, ih (A ++ [e]) hs', hsum]
      show _ = wulffPolyShoelace (v + wulffWalkSum A) (wulffWalkVec e :: wulffWalkEdges C)
      rw [wulffPolyShoelace]
      congr 1
      rcases (hL e (by rw [hs]; simp)).lt_or_eq with he | he
      · rw [hsupp A e C hs he]
        simp only [wulffWalkVec, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        ring
      · simp only [wulffWalkVec, ← he, zero_smul, add_zero, zero_mul, wulffPolyCross]
        ring
  unfold wulffWalkSetEnergy
  rw [key L [] (by simp), wcp_sum_nil, add_zero]

/-! ### Fan of triangles from a base point and the Lebesgue area of the vertex hull -/

/-- Union of the triangles `(a, uₖ, uₖ₊₁)` along the walk `L` started at `u`. -/
private noncomputable def wcpFan (a : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ) → Set (ℝ × ℝ)
  | _, [] => ∅
  | u, e :: L => wpvTri a u (u + wulffWalkVec e) ∪ wcpFan a (u + wulffWalkVec e) L

/-- `∑ₖ (uₖ − a) × (uₖ₊₁ − a)` along the walk `L` started at `u`. -/
private noncomputable def wcpFanSum (a : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | u, e :: L => wulffPolyCross (u - a) (u + wulffWalkVec e - a) +
      wcpFanSum a (u + wulffWalkVec e) L

private theorem wcp_fanSum_eq (a : ℝ × ℝ) : ∀ (L : List (ℝ × ℝ)) (u : ℝ × ℝ),
    wcpFanSum a u L =
      wulffPolyShoelace u (wulffWalkEdges L) - wulffPolyCross a (wulffWalkSum L)
  | [], u => by
    simp [wcpFanSum, wulffWalkEdges, wulffPolyShoelace, wcp_sum_nil, wulffPolyCross]
  | e :: L, u => by
    rw [wcpFanSum, wcp_fanSum_eq a L, wcp_sum_cons]
    show _ = wulffPolyShoelace u (wulffWalkVec e :: wulffWalkEdges L) - _
    rw [wulffPolyShoelace]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring

private theorem wcp_head (u : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    ∃ R, wulffWalkVerts u L = u :: R := by
  cases L <;> simp [wulffWalkVerts]

private theorem wcp_head_mem (u : ℝ × ℝ) (L : List (ℝ × ℝ)) : u ∈ wulffWalkVerts u L := by
  obtain ⟨R, hR⟩ := wcp_head u L
  rw [hR]
  exact List.mem_cons_self

private theorem wcp_tri_cross (a c u u' p : ℝ × ℝ) (s t : ℝ)
    (hp : p - a = s • (u - a) + t • (u' - a)) :
    wulffPolyCross c (p - a) = s * wulffPolyCross c (u - a) + t * wulffPolyCross c (u' - a) := by
  rw [hp]
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem wcp_fan_half (a c : ℝ × ℝ) : ∀ (L : List (ℝ × ℝ)) (u : ℝ × ℝ),
    (∀ q ∈ wulffWalkVerts u L, 0 ≤ wulffPolyCross c (q - a)) →
      wcpFan a u L ⊆ {p | 0 ≤ wulffPolyCross c (p - a)}
  | [], _, _ => by simp [wcpFan]
  | e :: L, u, h => by
    have h' : ∀ q ∈ wulffWalkVerts (u + wulffWalkVec e) L, 0 ≤ wulffPolyCross c (q - a) :=
      fun q hq => h q (by simp only [wulffWalkVerts]; exact List.mem_cons_of_mem _ hq)
    have hu := h u (wcp_head_mem u _)
    have hu' := h' _ (wcp_head_mem _ L)
    simp only [wcpFan]
    refine Set.union_subset ?_ (wcp_fan_half a c L _ h')
    rintro p ⟨s, t, hs, ht, -, hp⟩
    show 0 ≤ wulffPolyCross c (p - a)
    rw [wcp_tri_cross a c _ _ p s t hp]
    exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hu')

/-- If the vertices seen from `a` turn weakly left in walk order, the fan has Lebesgue measure at
least half the fan sum. -/
private theorem wcp_fan_vol (a : ℝ × ℝ) : ∀ (L : List (ℝ × ℝ)) (u : ℝ × ℝ) (S : Set (ℝ × ℝ)),
    (wulffWalkVerts u L).Pairwise (fun q r => 0 ≤ wulffPolyCross (q - a) (r - a)) →
    wcpFan a u L ⊆ S → ENNReal.ofReal (wcpFanSum a u L / 2) ≤ MeasureTheory.volume S
  | [], _, _, _, _ => by simp [wcpFanSum]
  | e :: L, u, S, hP, hS => by
    simp only [wulffWalkVerts, List.pairwise_cons] at hP
    obtain ⟨hrel, htail⟩ := hP
    simp only [wcpFan] at hS
    rw [wcpFanSum]
    set u' := u + wulffWalkVec e with hu'
    have hT : wpvTri a u u' ⊆ S := fun p hp => hS (Or.inl hp)
    have hF : wcpFan a u' L ⊆ S := fun p hp => hS (Or.inr hp)
    have hc0 : 0 ≤ wulffPolyCross (u - a) (u' - a) := hrel u' (wcp_head_mem u' L)
    have hlater : ∀ q ∈ wulffWalkVerts u' L, 0 ≤ wulffPolyCross (u' - a) (q - a) := by
      obtain ⟨R, hR⟩ := wcp_head u' L
      have ht := htail
      rw [hR] at ht ⊢
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_of_eq (by simp only [wulffPolyCross]; ring)
      · exact List.rel_of_pairwise_cons ht hq
    by_cases hz : u' - a = 0
    · have e0 : wulffPolyCross (u - a) (u' - a) = 0 := by rw [hz]; simp [wulffPolyCross]
      rw [e0, zero_add]
      exact wcp_fan_vol a L u' S htail hF
    · set H : Set (ℝ × ℝ) := {p | wulffPolyCross (u' - a) (p - a) < 0} with hH
      have hHm : MeasurableSet H := by
        simp only [hH, wulffPolyCross, Prod.fst_sub, Prod.snd_sub]
        exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
      have hline := wpv_line_null a (u' - a) hz
      have k1 : wpvTri a u u' ⊆ (S ∩ H) ∪ {p | wulffPolyCross (u' - a) (p - a) = 0} := by
        intro p hp
        obtain ⟨s, t, hs, -, -, hpe⟩ := id hp
        have hv : wulffPolyCross (u' - a) (p - a) ≤ 0 := by
          rw [wcp_tri_cross a (u' - a) u u' p s t hpe]
          have e1 : wulffPolyCross (u' - a) (u - a) = -wulffPolyCross (u - a) (u' - a) := by
            simp only [wulffPolyCross]; ring
          have e2 : wulffPolyCross (u' - a) (u' - a) = 0 := by simp only [wulffPolyCross]; ring
          rw [e1, e2, mul_zero, add_zero, mul_neg]
          exact neg_nonpos.mpr (mul_nonneg hs hc0)
        rcases hv.lt_or_eq with h | h
        · exact Or.inl ⟨hT hp, h⟩
        · exact Or.inr h
      have k2 : wcpFan a u' L ⊆ S \ H := fun p hp =>
        ⟨hF hp, show ¬ (wulffPolyCross (u' - a) (p - a) < 0) from
          not_lt.mpr (wcp_fan_half a (u' - a) L u' hlater hp)⟩
      have e1 : MeasureTheory.volume (wpvTri a u u') ≤ MeasureTheory.volume (S ∩ H) := by
        calc MeasureTheory.volume (wpvTri a u u')
            ≤ MeasureTheory.volume ((S ∩ H) ∪ {p | wulffPolyCross (u' - a) (p - a) = 0}) :=
              MeasureTheory.measure_mono k1
          _ ≤ MeasureTheory.volume (S ∩ H) +
              MeasureTheory.volume {p : ℝ × ℝ | wulffPolyCross (u' - a) (p - a) = 0} :=
              MeasureTheory.measure_union_le _ _
          _ = _ := by rw [hline, add_zero]
      have e2 := wcp_fan_vol a L u' (S \ H) htail k2
      calc ENNReal.ofReal ((wulffPolyCross (u - a) (u' - a) + wcpFanSum a u' L) / 2)
          ≤ ENNReal.ofReal (wulffPolyCross (u - a) (u' - a) / 2) +
              ENNReal.ofReal (wcpFanSum a u' L / 2) := by
            rw [add_div]; exact ENNReal.ofReal_add_le
        _ ≤ MeasureTheory.volume (S ∩ H) + MeasureTheory.volume (S \ H) := by
            refine add_le_add ?_ e2
            refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((wpe_tri_ge a u u').trans e1)
            have := le_abs_self (wulffPolyCross (u - a) (u' - a))
            linarith
        _ = MeasureTheory.volume S := MeasureTheory.measure_inter_add_sdiff S hHm

private theorem wcp_tri_sub {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b c : ℝ × ℝ} (ha : a ∈ K)
    (hb : b ∈ K) (hc : c ∈ K) : wpvTri a b c ⊆ K := by
  rintro p ⟨s, t, hs, ht, hst, hp⟩
  have hp' : p = a + (s • (b - a) + t • (c - a)) := by rw [← hp]; abel
  rcases (add_nonneg hs ht).lt_or_eq with hpos | hzero
  · have hne : s + t ≠ 0 := hpos.ne'
    have hq : (s / (s + t)) • b + (t / (s + t)) • c ∈ K :=
      hK hb hc (div_nonneg hs hpos.le) (div_nonneg ht hpos.le) (by rw [← add_div, div_self hne])
    have h1 : (s + t) * (s / (s + t)) = s := by field_simp
    have h2 : (s + t) * (t / (s + t)) = t := by field_simp
    have e : p = (1 - (s + t)) • a + (s + t) • ((s / (s + t)) • b + (t / (s + t)) • c) := by
      rw [hp', smul_add, smul_smul, smul_smul, h1, h2, sub_smul, add_smul, one_smul, smul_sub,
        smul_sub]
      abel
    rw [e]
    exact hK ha hq (by linarith) hpos.le (by ring)
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    rw [hp', hs0, ht0, zero_smul, zero_smul, add_zero, add_zero]
    exact ha

private theorem wcp_fan_sub {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (a : ℝ × ℝ) (ha : a ∈ K) :
    ∀ (L : List (ℝ × ℝ)) (u : ℝ × ℝ), (∀ q ∈ wulffWalkVerts u L, q ∈ K) → wcpFan a u L ⊆ K
  | [], _, _ => by simp [wcpFan]
  | e :: L, u, h => by
    have h' : ∀ q ∈ wulffWalkVerts (u + wulffWalkVec e) L, q ∈ K :=
      fun q hq => h q (by simp only [wulffWalkVerts]; exact List.mem_cons_of_mem _ hq)
    simp only [wcpFan]
    exact Set.union_subset (wcp_tri_sub hK ha (h u (wcp_head_mem u _)) (h' _ (wcp_head_mem _ L)))
      (wcp_fan_sub hK a ha L _ h')

private theorem wcp_pairwise (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (htri : ∀ p q r : ℝ × ℝ, [p, q, r].Sublist (wulffWalkVerts v L) →
      0 ≤ wulffPolyCross (q - p) (r - q)) :
    (wulffWalkVerts v L).Pairwise (fun q r => 0 ≤ wulffPolyCross (q - v) (r - v)) := by
  obtain ⟨R, hR⟩ := wcp_head v L
  rw [List.pairwise_iff_forall_sublist]
  intro q r hqr
  have hqr' := hqr
  rw [hR] at hqr'
  rcases List.sublist_cons_iff.mp hqr' with h | ⟨r', hr', -⟩
  · have h3 : [v, q, r].Sublist (wulffWalkVerts v L) := by rw [hR]; exact h.cons_cons v
    have := htri v q r h3
    have e : wulffPolyCross (q - v) (r - v) = wulffPolyCross (q - v) (r - q) := by
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]; exact this
  · obtain ⟨rfl, -⟩ := List.cons.inj hr'
    exact le_of_eq (by simp [wulffPolyCross])

private theorem wcp_verts_shift (d : ℝ × ℝ) : ∀ (L : List (ℝ × ℝ)) (w : ℝ × ℝ),
    wulffWalkVerts (d + w) L = (wulffWalkVerts w L).map (d + ·)
  | [], w => by simp [wulffWalkVerts]
  | e :: L, w => by
    simp only [wulffWalkVerts, List.map_cons, add_assoc]
    rw [wcp_verts_shift d L]

private theorem wcp_polyverts_shift (d : ℝ × ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyVerts (d + w) T = (wulffPolyVerts w T).map (d + ·)
  | [], w => by simp [wulffPolyVerts]
  | t :: T, w => by
    simp only [wulffPolyVerts, List.map_cons, add_assoc]
    rw [wcp_polyverts_shift d T]

private theorem wcp_set_vadd (d : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    {q | q ∈ l.map (d + ·)} = d +ᵥ {q | q ∈ l} := by
  ext q
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_vadd_set, vadd_eq_add]

/-- **The vertex hull of an equality walk is the convex polygon of its edge lengths.** Under the
hypotheses of `wulff_walk_eq_convex_position` and with positive shoelace sum, the convex hull of
the vertices of `L` is the vertex hull of an admissible convex closed polygon of positive area whose
facet directions contain every edge direction of `L` and whose edge length in each facet direction
is the total length of `L` in that direction. -/
theorem wulff_walk_eq_hull_polygon (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L)) :
    ∃ (w : ℝ × ℝ) (T' : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T'.map Prod.fst) ∧
      (∀ t ∈ T', 0 ≤ t.2.2) ∧ wulffPolyYSum T' = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY T') ∧
      (∀ e ∈ L, ∃ t ∈ T', wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      (∀ t ∈ T', wulffWalkLength L t.1 = t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} = convexHull ℝ {u | u ∈ wulffPolyVerts w T'} := by
  have : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hbase : ∀ u, wulffPolyShoelace u (wulffWalkEdges L) =
      wulffPolyShoelace v (wulffWalkEdges L) := by
    intro u
    have h1 := wcp_sh_shift v (u - v) (wulffWalkEdges L)
    have h2 : (wulffWalkEdges L).sum = 0 := hclosed
    rw [h2, show v + (u - v) = u by abel] at h1
    rw [h1]
    simp [wulffPolyCross]
  have hfan : ∀ u, ENNReal.ofReal (wulffPolyShoelace v (wulffWalkEdges L) / 2) ≤
      MeasureTheory.volume (convexHull ℝ {q | q ∈ wulffWalkVerts u L}) := by
    intro u
    have hEq' : wulffPolyShoelace u (wulffWalkEdges L) =
        wulffPolyShoelace v' (wulffPolyEdgesX T) := by rw [hbase u, hEq]
    have htri := wulff_walk_eq_convex_position u v' T L hA hL hdir hlen hclosed hEq'
    have hF := wcp_fan_vol u L u _ (wcp_pairwise u L htri)
      (wcp_fan_sub (convex_convexHull ℝ _) u (subset_convexHull ℝ _ (wcp_head_mem u L)) L u
        (fun q hq => subset_convexHull ℝ {q | q ∈ wulffWalkVerts u L} hq))
    have e : wcpFanSum u u L = wulffPolyShoelace v (wulffWalkEdges L) := by
      rw [wcp_fanSum_eq, hclosed, hbase u]
      simp [wulffPolyCross]
    rwa [e] at hF
  set K := convexHull ℝ {q | q ∈ wulffWalkVerts v L} with hKdef
  have hKpos : 0 < MeasureTheory.volume K :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) (hfan v)
  obtain ⟨c, hc⟩ : (interior K).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : K ⊆ frontier K := by
      intro p hp
      have h := subset_closure hp
      rwa [closure_eq_interior_union_frontier, hne, Set.empty_union] at h
    have h0 := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub).trans_eq
      (Convex.addHaar_frontier MeasureTheory.volume (convex_convexHull ℝ _))
    exact absurd (le_antisymm h0 (zero_le)) hKpos.ne'
  set W := convexHull ℝ {q | q ∈ wulffWalkVerts (-c + v) L} with hWdef
  have hW : W = (-c) +ᵥ K := by
    rw [hWdef, hKdef, ← convexHull_vadd, wcp_verts_shift, wcp_set_vadd]
  have hpre : (-c) +ᵥ K = (fun p => p + c) ⁻¹' K := by
    ext p
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [show -c + y + c = y by abel]
    · intro h
      exact ⟨p + c, h, by abel⟩
  have hWc : IsCompact W := (List.finite_toSet _).isCompact_convexHull ℝ
  have h0 : (0 : ℝ × ℝ) ∈ interior W := by
    rw [hW, hpre]
    exact preimage_interior_subset_interior_preimage
      (by fun_prop : Continuous fun p : ℝ × ℝ => p + c) (by simpa using hc)
  have hEW : wulffWalkSetEnergy W L = wulffPolyShoelace v (wulffWalkEdges L) := by
    have hEq' : wulffPolyShoelace (-c + v) (wulffWalkEdges L) =
        wulffPolyShoelace v' (wulffPolyEdgesX T) := by rw [hbase, hEq]
    rw [hWdef, wulff_walk_eq_hull_energy (-c + v) v' T L hA hL hdir hlen hclosed hEq', hbase]
  have hfin : MeasureTheory.volume W ≠ ⊤ := hWc.measure_lt_top.ne
  have hle := wulff_body_volume_energy_sq W hWc.isBounded h0 v L hL hclosed
  rw [hEW] at hle
  have hle' : 2 * (MeasureTheory.volume W).toReal ≤ wulffPolyShoelace v (wulffWalkEdges L) := by
    have h2 : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) ≤
        wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v (wulffWalkEdges L) := by
      rw [← sq]
      exact hle
    exact le_of_mul_le_mul_left h2 hS
  have hge : wulffPolyShoelace v (wulffWalkEdges L) / 2 ≤ (MeasureTheory.volume W).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp (hfan (-c + v))
  have hvolW : 2 * (MeasureTheory.volume W).toReal = wulffPolyShoelace v (wulffWalkEdges L) := by
    linarith
  have hEqW : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2 := by
    rw [hvolW, hEW]
    ring
  obtain ⟨w, T', k, hA', hy', hY', hpos', hWeq, hdir', hk, hlen', hSk⟩ :=
    (wulff_body_volume_energy_eq_iff W hWc h0 v L hL hclosed hS).mp hEqW
  have hvol := wulff_polygon_volume_eq w T' hA' hy' hY' hpos'
  rw [← hWeq] at hvol
  have hvr : (MeasureTheory.volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T') / 2 := by
    rw [hvol, ENNReal.toReal_ofReal (by linarith)]
  have hQS : wulffPolyShoelace w (wulffPolyEdgesY T') = wulffPolyShoelace v (wulffWalkEdges L) := by
    linarith
  have hk1 : k = 1 := by
    have h1 : (k ^ 2 - 1) * wulffPolyShoelace w (wulffPolyEdgesY T') = 0 := by
      linear_combination -hSk - hQS
    have h2 : k ^ 2 - 1 = 0 := (mul_eq_zero.mp h1).resolve_right hpos'.ne'
    have h3 : (k - 1) * (k + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  refine ⟨c + w, T', hA', hy', hY', ?_, hdir', fun t ht => by rw [hlen' t ht, hk1, one_mul], ?_⟩
  · have h1 := wcp_sh_shift w c (wulffPolyEdgesY T')
    have h2 : (wulffPolyEdgesY T').sum = 0 := hY'
    rw [h2, add_comm w c] at h1
    rw [h1]
    simpa [wulffPolyCross] using hpos'
  · rw [wcp_polyverts_shift, wcp_set_vadd, convexHull_vadd, ← hWeq, hW, vadd_neg_vadd]

private theorem wcp_sh_scale (k : ℝ) : ∀ (E : List (ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyShoelace (k • w) (E.map (k • ·)) = k ^ 2 * wulffPolyShoelace w E
  | [], _ => by simp [wulffPolyShoelace]
  | e :: E, w => by
    rw [List.map_cons, wulffPolyShoelace, wulffPolyShoelace, ← smul_add, wcp_sh_scale k E]
    simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    ring

/-- **Equality case of the Lebesgue-area Wulff inequality, hull form.** For compact `W` with `0`
in its interior and a closed walk `L` with nonnegative lengths and positive shoelace sum, equality
`(2A(L)) · (2|W|) = E_W(L)²` implies: `W` is the vertex hull of an admissible convex closed polygon
`T` (edge lengths `yᵢ`) whose facet directions contain those of `L`, the per-direction lengths of
`L` are `k yᵢ` with `k > 0`, and the vertex hull of `L` is the vertex hull of an admissible convex
closed polygon `T'` whose edge length in each of its facet directions is the total length of `L` in
that direction (so `k` times the corresponding edge length of `W`, `0` in directions not used). -/
theorem wulff_body_volume_energy_eq_hull (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L))
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ) (w' : ℝ × ℝ) (T' : List (ℝ × ℝ × ℝ)),
      WulffPolyAngles (T.map Prod.fst) ∧ (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      0 < k ∧ (∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) ∧
      WulffPolyAngles (T'.map Prod.fst) ∧ (∀ t ∈ T', 0 ≤ t.2.2) ∧ wulffPolyYSum T' = 0 ∧
      0 < wulffPolyShoelace w' (wulffPolyEdgesY T') ∧
      (∀ e ∈ L, ∃ t ∈ T', wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      (∀ t ∈ T', wulffWalkLength L t.1 = t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} = convexHull ℝ {u | u ∈ wulffPolyVerts w' T'} := by
  obtain ⟨w, T, k, hA, hy, hY, hpos, hW, hdir, hk, hlen, hSk⟩ :=
    (wulff_body_volume_energy_eq_iff W hWc h0 v L hL hclosed hS).mp hEq
  set Tk := T.map fun t => (t.1, k * t.2.2, t.2.2) with hTk
  have hAk : WulffPolyAngles (Tk.map Prod.fst) := by
    rw [hTk, List.map_map]
    exact hA
  have hlenk : ∀ t ∈ Tk, wulffWalkLength L t.1 = t.2.1 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hlen s hs
  have hdirk : ∀ e ∈ L, ∃ t ∈ Tk, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨s, hs, hse⟩ := hdir e he
    exact ⟨(s.1, k * s.2.2, s.2.2), List.mem_map.mpr ⟨s, hs, rfl⟩, hse⟩
  have hEk : wulffPolyEdgesX Tk = (wulffPolyEdgesY T).map (k • ·) := by
    simp only [hTk, wulffPolyEdgesX, wulffPolyEdgesY, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [smul_smul]
  have hEqk : wulffPolyShoelace v (wulffWalkEdges L) =
      wulffPolyShoelace (k • w) (wulffPolyEdgesX Tk) := by
    rw [hEk, wcp_sh_scale, hSk]
  obtain ⟨w', T', hA', hy', hY', hpos', hdir', hlen', hK⟩ :=
    wulff_walk_eq_hull_polygon v (k • w) Tk L hAk hL hdirk hlenk hclosed hEqk hS
  exact ⟨w, T, k, w', T', hA, hy, hY, hpos, hW, hdir, hk, hlen, hA', hy', hY', hpos', hdir', hlen',
    hK⟩

end Coelestis.Surface
