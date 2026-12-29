import Coelestis.Surface.WulffPolygonEquality

/-!
# SF-09 · Wulff inequality and minimality for non-convex polygonal competitors

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski`: admissible
edge directions `dᵢ = (cos φᵢ, sin φᵢ)` (angles increasing, consecutive gaps including the
wrap-around gap in `(0, π)`), outward normals `nᵢ = (sin φᵢ, −cos φᵢ)`, Wulff polygon `W` with edge
lengths `yᵢ` and support numbers `γᵢ`. The competitor is now any **closed polygonal walk**: a list of
edges `(ψₖ, ℓₖ)`, `ℓₖ ≥ 0`, traversed in the given order, each edge pointing in one of the facet
directions (`(cos ψₖ, sin ψₖ) = dᵢ` for some `i`). Edges may come in any order, the same direction
may occur several times, and the walk may be non-convex or self-intersecting; its area is the signed
shoelace area. Every simple counterclockwise polygon (convex or not) with edges in the facet
directions is such a walk, with shoelace sum equal to twice its area. The crystalline energy of the
walk is `∑ᵢ γᵢ · (total length of its edges in direction dᵢ)`.

**Results.**
* `wulff_walk_area_le`: the convex polygon obtained by sorting the walk's edges by angle (edge
  length `xᵢ` = total length of the walk in direction `dᵢ`) closes, and its area is at least the
  walk's signed area.
* `wulff_walk_energy_sq`: the Wulff inequality `E² ≥ 4 A(walk) A(W)` for walks.
* `wulff_walk_minimizes`: among walks with the area of `W`, the energy of `W` is minimal.

**Polygon class and what is not covered.** The comparison is with the *convex rearrangement* (same
edge vectors, sorted by angle), not with the convex hull: it has the same crystalline energy as the
walk, so only the area comparison is needed. A polygon with an edge direction outside the facet set
is covered after inserting that direction into the list with `W`-length `0` (its support number is
then `h_W(n)`), provided the enlarged angle list is still admissible. Not covered: the statement that
the convex hull of a simple polygon has no larger crystalline energy (its edges need not lie in the
facet directions), curved boundaries, dimension three.

**Proof sketch.** Write `S(L) = ∑_{j<k} eⱼ × eₖ` for the edge vectors; for a closed walk this is the
shoelace sum and is invariant under cyclic rotation. (1) *Merging*: two edges `a₁, a₂` in the same
direction `d` with a block `X` between them can be made adjacent, either by moving `a₁` forward past
`X` (change `2|a₁| (s_X × d)`) or `a₂` backward (change `2|a₂| (d × s_X)`); one change is `≥ 0`, and
adjacent parallel edges merge without changing `S`. Hence all edges in one direction can be merged
into one without decreasing `S`. (2) *Corner cutting*, as in `wulff_polygon_minkowski`: replacing
the single edge `ℓ dₖ` by `αℓ dₖ₋₁, βℓ dₖ₊₁` adds `αβ sin(φₖ₊₁ − φₖ₋₁) ℓ²` to `S`, exactly the
amount added to the area form `Q` of the sorted polygon; this reduces five or more directions to
four. (3) *Half-plane base*: if three directions satisfy `dᵢ × dⱼ ≥ 0` in the listed order, then
for any open walk on them `S` is at most its value for the sorted order (induction on the walk).
With three or four admissible directions, merging one direction and rotating it to the front leaves
such a three-direction walk (for a triangle with a dummy direction of length `0`; for four
directions either `φ₁, φ₂, φ₃` or `φ₃, φ₀ + 2π, φ₁ + 2π`), and closure identifies the bound with `Q`.

Catalogue: SF-09 (proposed SF-09.8–SF-09.9).

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Edge vector `ℓ (cos ψ, sin ψ)` of a walk entry `(ψ, ℓ)`. -/
noncomputable def wulffWalkVec (e : ℝ × ℝ) : ℝ × ℝ := e.2 • wulffPolyDir e.1

/-- Edge vectors of a polygonal walk, given as entries `(ψ, ℓ)` in traversal order. -/
noncomputable def wulffWalkEdges (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := L.map wulffWalkVec

/-- Sum of the edge vectors; the walk is closed when it vanishes. -/
noncomputable def wulffWalkSum (L : List (ℝ × ℝ)) : ℝ × ℝ := (wulffWalkEdges L).sum

/-- Total length of the edges of `L` pointing in the direction `(cos φ, sin φ)`. -/
noncomputable def wulffWalkLength (L : List (ℝ × ℝ)) (φ : ℝ) : ℝ :=
  (L.map fun e => if wulffPolyDir e.1 = wulffPolyDir φ then e.2 else 0).sum

/-- Crystalline energy of the walk `L`: `∑ᵢ γᵢ · (total length of the edges of L in direction dᵢ)`,
with the support numbers `γᵢ` of the Wulff polygon with first vertex `w` and edge list `T`. -/
noncomputable def wulffWalkEnergy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)) : ℝ :=
  (List.zipWith (· * ·) (wulffPolySupport w T) (T.map fun t => wulffWalkLength L t.1)).sum

/-! ### Walk sums, lengths and the area form `S` -/

/-- `S(L) = ∑_{j<k} eⱼ × eₖ`, twice the signed area of a closed walk. -/
private noncomputable def wkS : List (ℝ × ℝ) → ℝ
  | [] => 0
  | e :: L => wulffPolyCross (wulffWalkVec e) (wulffWalkSum L) + wkS L

private theorem wk_sum_nil : wulffWalkSum [] = 0 := by simp [wulffWalkSum, wulffWalkEdges]

private theorem wk_sum_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkSum (e :: L) = wulffWalkVec e + wulffWalkSum L := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wk_sum_append (A B : List (ℝ × ℝ)) :
    wulffWalkSum (A ++ B) = wulffWalkSum A + wulffWalkSum B := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wkS_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wkS (e :: L) = wulffPolyCross (wulffWalkVec e) (wulffWalkSum L) + wkS L := rfl

private theorem wkS_append (A B : List (ℝ × ℝ)) :
    wkS (A ++ B) = wkS A + wkS B + wulffPolyCross (wulffWalkSum A) (wulffWalkSum B) := by
  induction A with
  | nil => simp [wkS, wk_sum_nil, wulffPolyCross]
  | cons e A ih =>
    rw [List.cons_append, wkS_cons, wkS_cons, ih, wk_sum_append, wk_sum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring

/-- `S` is invariant under cyclic rotation of a closed walk. -/
private theorem wkS_rotate (A B : List (ℝ × ℝ)) (h : wulffWalkSum (A ++ B) = 0) :
    wkS (A ++ B) = wkS (B ++ A) := by
  rw [wk_sum_append] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [wkS_append, wkS_append]
  simp only [wulffPolyCross]
  have e1 : (wulffWalkSum B).1 = -(wulffWalkSum A).1 := by linarith
  have e2 : (wulffWalkSum B).2 = -(wulffWalkSum A).2 := by linarith
  rw [e1, e2]
  ring

private theorem wk_shoelace (v : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyCross v (wulffWalkSum L) + wkS L := by
  induction L generalizing v with
  | nil => simp [wulffWalkEdges, wulffPolyShoelace, wk_sum_nil, wkS, wulffPolyCross]
  | cons e L ih =>
    have hE : wulffWalkEdges (e :: L) = wulffWalkVec e :: wulffWalkEdges L := rfl
    rw [hE, wulffPolyShoelace, ih, wk_sum_cons, wkS_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring

private theorem wk_len_nil (φ : ℝ) : wulffWalkLength [] φ = 0 := by simp [wulffWalkLength]

private theorem wk_len_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) (φ : ℝ) :
    wulffWalkLength (e :: L) φ =
      (if wulffPolyDir e.1 = wulffPolyDir φ then e.2 else 0) + wulffWalkLength L φ := by
  simp only [wulffWalkLength, List.map_cons, List.sum_cons]

private theorem wk_len_append (A B : List (ℝ × ℝ)) (φ : ℝ) :
    wulffWalkLength (A ++ B) φ = wulffWalkLength A φ + wulffWalkLength B φ := by
  simp only [wulffWalkLength, List.map_append, List.sum_append]

private theorem wk_len_zero (φ : ℝ) : ∀ L : List (ℝ × ℝ),
    (∀ e ∈ L, wulffPolyDir e.1 ≠ wulffPolyDir φ) → wulffWalkLength L φ = 0
  | [], _ => wk_len_nil φ
  | e :: L, h => by
    rw [wk_len_cons, ite_eq_right (h e (by simp)),
      wk_len_zero φ L (fun f hf => h f (by simp [hf])), zero_add]

private theorem wk_len_nonneg (φ : ℝ) : ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
    0 ≤ wulffWalkLength L φ
  | [], _ => (wk_len_nil φ).ge
  | e :: L, h => by
    rw [wk_len_cons]
    refine add_nonneg ?_ (wk_len_nonneg φ L (fun f hf => h f (by simp [hf])))
    split_ifs
    · exact h e (by simp)
    · exact le_refl 0

private theorem wk_cross_dir (a b : ℝ) :
    wulffPolyCross (wulffPolyDir a) (wulffPolyDir b) = sin (b - a) := by
  simp only [wulffPolyCross, wulffPolyDir, sin_sub]
  ring

private theorem wk_dir_ne {a b : ℝ} (hab : a < b) (hba : b - a < 2 * π) :
    wulffPolyDir a ≠ wulffPolyDir b := by
  intro h
  have hc : cos a = cos b := congrArg Prod.fst h
  have hs : sin a = sin b := congrArg Prod.snd h
  have h1 : cos (b - a) = 1 := by
    rw [cos_sub, ← hc, ← hs]
    linear_combination sin_sq_add_cos_sq a
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hba).mp h1
  linarith

/-! ### Merging the edges of one direction -/

/-- All edges of `L` in the direction of `b` can be merged into one edge `(b, total length)` without
decreasing `S`; the other edges keep their order, and sum and lengths are unchanged. -/
private theorem wk_merge (b : ℝ) : ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
    ∃ P Q : List (ℝ × ℝ), (∀ e ∈ P ++ Q, e ∈ L ∧ wulffPolyDir e.1 ≠ wulffPolyDir b) ∧
      wkS L ≤ wkS (P ++ (b, wulffWalkLength L b) :: Q) ∧
      wulffWalkSum (P ++ (b, wulffWalkLength L b) :: Q) = wulffWalkSum L ∧
      ∀ φ, wulffWalkLength (P ++ (b, wulffWalkLength L b) :: Q) φ = wulffWalkLength L φ
  | [], _ => by
    refine ⟨[], [], by simp, ?_, ?_, fun φ => ?_⟩
    · simp [wkS, wk_len_nil, wulffWalkVec, wk_sum_nil, wulffPolyCross]
    · simp [wk_len_nil, wk_sum_cons, wk_sum_nil, wulffWalkVec]
    · simp [wk_len_nil, wk_len_cons]
  | e :: L, hL => by
    have hL' : ∀ f ∈ L, 0 ≤ f.2 := fun f hf => hL f (by simp [hf])
    obtain ⟨P, Q, hPQ, hS, hsum, hlen⟩ := wk_merge b L hL'
    have hl0 : 0 ≤ wulffWalkLength L b := wk_len_nonneg b L hL'
    have he0 : 0 ≤ e.2 := hL e (by simp)
    have hS' : wkS (e :: L) ≤ wkS (e :: (P ++ (b, wulffWalkLength L b) :: Q)) := by
      rw [wkS_cons, wkS_cons, hsum]; linarith
    by_cases hb : wulffPolyDir e.1 = wulffPolyDir b
    · have hlb : wulffWalkLength (e :: L) b = e.2 + wulffWalkLength L b := by
        rw [wk_len_cons, ite_eq_left hb]
      rw [hlb]
      generalize wulffWalkLength L b = l at hS hsum hlen hl0 hS'
      have hlen' : ∀ φ, wulffWalkLength (e :: L) φ =
          (if wulffPolyDir b = wulffPolyDir φ then e.2 + l else 0) + wulffWalkLength P φ +
            wulffWalkLength Q φ := by
        intro φ
        have h := hlen φ
        rw [wk_len_append, wk_len_cons] at h
        rw [wk_len_cons, ← h, hb]
        dsimp only
        split_ifs <;> ring
      have hsum' : wulffWalkSum (e :: L) =
          (e.2 + l) • wulffPolyDir b + wulffWalkSum P + wulffWalkSum Q := by
        rw [wk_sum_cons, ← hsum, wk_sum_append, wk_sum_cons]
        simp only [wulffWalkVec, hb, add_smul]
        abel
      by_cases hc : 0 ≤ wulffPolyCross (wulffWalkSum P) (wulffPolyDir b)
      · refine ⟨P, Q, fun f hf => ⟨List.mem_cons_of_mem e (hPQ f hf).1, (hPQ f hf).2⟩, ?_, ?_, ?_⟩
        · refine le_trans hS' (le_of_sub_nonneg ?_)
          simp only [wkS_cons, wkS_append, wk_sum_append, wk_sum_cons, wulffWalkVec, hb,
            wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hc ⊢
          nlinarith [mul_nonneg he0 hc]
        · rw [hsum', wk_sum_append, wk_sum_cons]
          simp only [wulffWalkVec]
          abel
        · intro φ
          rw [hlen' φ, wk_len_append, wk_len_cons]
          dsimp only
          split_ifs <;> ring
      · have hc' : wulffPolyCross (wulffWalkSum P) (wulffPolyDir b) ≤ 0 := le_of_lt (not_le.mp hc)
        refine ⟨[], P ++ Q, fun f hf => ?_, ?_, ?_, ?_⟩
        · have hf' : f ∈ P ++ Q := by simpa using hf
          exact ⟨List.mem_cons_of_mem e (hPQ f hf').1, (hPQ f hf').2⟩
        · refine le_trans hS' (le_of_sub_nonneg ?_)
          simp only [List.nil_append, wkS_cons, wkS_append, wk_sum_append, wk_sum_cons,
            wulffWalkVec, hb, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul] at hc' ⊢
          nlinarith [mul_nonneg hl0 (neg_nonneg.mpr hc')]
        · rw [List.nil_append, hsum', wk_sum_cons, wk_sum_append]
          simp only [wulffWalkVec]
          abel
        · intro φ
          rw [List.nil_append, hlen' φ, wk_len_cons, wk_len_append]
          dsimp only
          split_ifs <;> ring
    · have hlb : wulffWalkLength (e :: L) b = wulffWalkLength L b := by
        rw [wk_len_cons, ite_eq_right hb, zero_add]
      rw [hlb]
      refine ⟨e :: P, Q, fun f hf => ?_, ?_, ?_, ?_⟩
      · rw [List.cons_append] at hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨by simp, hb⟩
        · exact ⟨List.mem_cons_of_mem _ (hPQ f hf).1, (hPQ f hf).2⟩
      · rw [List.cons_append]; exact hS'
      · rw [List.cons_append, wk_sum_cons, wk_sum_cons, hsum]
      · intro φ
        rw [List.cons_append, wk_len_cons, wk_len_cons, hlen φ]

/-! ### Corner cutting for walks -/

private theorem wk_dir_between {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c - a < π) :
    ∃ α β : ℝ, cos b = α * cos a + β * cos c ∧ sin b = α * sin a + β * sin c ∧ 0 ≤ α ∧ 0 ≤ β := by
  have hs : 0 < sin (c - a) := sin_pos_of_pos_of_lt_pi (by linarith) hca
  have h1 : 0 < sin (c - b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have kc : sin (c - b) * cos a + sin (b - a) * cos c = cos b * sin (c - a) := by
    simp only [sin_sub]; ring
  have ks : sin (c - b) * sin a + sin (b - a) * sin c = sin b * sin (c - a) := by
    simp only [sin_sub]; ring
  refine ⟨sin (c - b) / sin (c - a), sin (b - a) / sin (c - a), ?_, ?_,
    div_nonneg h1.le hs.le, div_nonneg h2.le hs.le⟩
  · rw [show sin (c - b) / sin (c - a) * cos a + sin (b - a) / sin (c - a) * cos c =
        (sin (c - b) * cos a + sin (b - a) * cos c) / sin (c - a) by ring, kc,
      mul_div_assoc, div_self hs.ne', mul_one]
  · rw [show sin (c - b) / sin (c - a) * sin a + sin (b - a) / sin (c - a) * sin c =
        (sin (c - b) * sin a + sin (b - a) * sin c) / sin (c - a) by ring, ks,
      mul_div_assoc, div_self hs.ne', mul_one]

private theorem wk_cut (P Q : List (ℝ × ℝ)) (a b c ℓ α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c) :
    wkS (P ++ (a, α * ℓ) :: (c, β * ℓ) :: Q) =
        wkS (P ++ (b, ℓ) :: Q) + α * β * sin (c - a) * ℓ * ℓ ∧
      wulffWalkSum (P ++ (a, α * ℓ) :: (c, β * ℓ) :: Q) = wulffWalkSum (P ++ (b, ℓ) :: Q) := by
  have hv : wulffWalkVec (a, α * ℓ) + wulffWalkVec (c, β * ℓ) = wulffWalkVec (b, ℓ) := by
    refine Prod.ext ?_ ?_
    · simp only [wulffWalkVec, wulffPolyDir, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hcos]; ring
    · simp only [wulffWalkVec, wulffPolyDir, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hsin]; ring
  refine ⟨?_, ?_⟩
  · simp only [wkS_append, wkS_cons, wk_sum_cons]
    rw [← hv]
    simp only [wulffWalkVec, wulffPolyDir, wulffPolyCross, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [sin_sub]
    ring
  · simp only [wk_sum_append, wk_sum_cons, ← hv]
    abel

/-! ### Three directions in a half-plane -/

/-- For an open walk on three directions with `dᵢ × dⱼ ≥ 0` (listed order), `S` is at most its value
`∑_{i<j} XᵢXⱼ (dᵢ × dⱼ)` for the sorted walk with the same total lengths `Xᵢ`. -/
private theorem wk_half (p1 p2 p3 : ℝ)
    (h12 : 0 ≤ wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p2))
    (h13 : 0 ≤ wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p3))
    (h23 : 0 ≤ wulffPolyCross (wulffPolyDir p2) (wulffPolyDir p3))
    (d12 : wulffPolyDir p1 ≠ wulffPolyDir p2) (d13 : wulffPolyDir p1 ≠ wulffPolyDir p3)
    (d23 : wulffPolyDir p2 ≠ wulffPolyDir p3) :
    ∀ R : List (ℝ × ℝ), (∀ e ∈ R, 0 ≤ e.2) →
      (∀ e ∈ R, wulffPolyDir e.1 = wulffPolyDir p1 ∨ wulffPolyDir e.1 = wulffPolyDir p2 ∨
        wulffPolyDir e.1 = wulffPolyDir p3) →
      wulffWalkSum R = wulffWalkLength R p1 • wulffPolyDir p1 +
          wulffWalkLength R p2 • wulffPolyDir p2 + wulffWalkLength R p3 • wulffPolyDir p3 ∧
        wkS R ≤ wulffWalkLength R p1 * wulffWalkLength R p2 *
              wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p2) +
            wulffWalkLength R p1 * wulffWalkLength R p3 *
              wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p3) +
            wulffWalkLength R p2 * wulffWalkLength R p3 *
              wulffPolyCross (wulffPolyDir p2) (wulffPolyDir p3)
  | [], _, _ => ⟨by simp [wk_sum_nil, wk_len_nil], by simp [wk_len_nil, wkS]⟩
  | r :: R, hR, hD => by
    have hR' : ∀ e ∈ R, 0 ≤ e.2 := fun e he => hR e (by simp [he])
    obtain ⟨ih1, ih2⟩ := wk_half p1 p2 p3 h12 h13 h23 d12 d13 d23 R hR'
      (fun e he => hD e (by simp [he]))
    have hr : 0 ≤ r.2 := hR r (by simp)
    have X1 := wk_len_nonneg p1 R hR'
    have X2 := wk_len_nonneg p2 R hR'
    have X3 := wk_len_nonneg p3 R hR'
    rw [wk_len_cons, wk_len_cons, wk_len_cons, wk_sum_cons, wkS_cons, ih1]
    simp only [wulffPolyCross] at h12 h13 h23 ih2
    rcases hD r (by simp) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (fun h' => d12 (h.symm.trans h')),
        ite_eq_right (fun h' => d13 (h.symm.trans h'))]
      simp only [wulffWalkVec, h]
      refine ⟨?_, ?_⟩
      · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      · simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg hr X1) h12, mul_nonneg (mul_nonneg hr X1) h13,
          mul_nonneg (mul_nonneg hr X2) h23]
    · rw [ite_eq_right (fun h' => d12 (h'.symm.trans h)), ite_eq_left h,
        ite_eq_right (fun h' => d23 (h.symm.trans h'))]
      simp only [wulffWalkVec, h]
      refine ⟨?_, ?_⟩
      · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      · simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg hr X1) h12, mul_nonneg (mul_nonneg hr X1) h13,
          mul_nonneg (mul_nonneg hr X2) h23]
    · rw [ite_eq_right (fun h' => d13 (h'.symm.trans h)), ite_eq_right (fun h' => d23 (h'.symm.trans h)),
        ite_eq_left h]
      simp only [wulffWalkVec, h]
      refine ⟨?_, ?_⟩
      · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      · simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg hr X1) h12, mul_nonneg (mul_nonneg hr X1) h13,
          mul_nonneg (mul_nonneg hr X2) h23]

/-- A closed walk on a direction `b₀` and three half-plane directions: merge `b₀`, rotate it to the
front, and bound the rest by `wk_half`. -/
private theorem wk_base (b0 p1 p2 p3 : ℝ)
    (h12 : 0 ≤ wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p2))
    (h13 : 0 ≤ wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p3))
    (h23 : 0 ≤ wulffPolyCross (wulffPolyDir p2) (wulffPolyDir p3))
    (d12 : wulffPolyDir p1 ≠ wulffPolyDir p2) (d13 : wulffPolyDir p1 ≠ wulffPolyDir p3)
    (d23 : wulffPolyDir p2 ≠ wulffPolyDir p3) (d01 : wulffPolyDir b0 ≠ wulffPolyDir p1)
    (d02 : wulffPolyDir b0 ≠ wulffPolyDir p2) (d03 : wulffPolyDir b0 ≠ wulffPolyDir p3)
    (L : List (ℝ × ℝ)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hD : ∀ e ∈ L, wulffPolyDir e.1 = wulffPolyDir b0 ∨ wulffPolyDir e.1 = wulffPolyDir p1 ∨
      wulffPolyDir e.1 = wulffPolyDir p2 ∨ wulffPolyDir e.1 = wulffPolyDir p3)
    (hsum : wulffWalkSum L = 0) :
    wulffWalkLength L b0 • wulffPolyDir b0 + (wulffWalkLength L p1 • wulffPolyDir p1 +
        wulffWalkLength L p2 • wulffPolyDir p2 + wulffWalkLength L p3 • wulffPolyDir p3) = 0 ∧
      wkS L ≤ wulffPolyCross (wulffWalkLength L b0 • wulffPolyDir b0)
          (wulffWalkLength L p1 • wulffPolyDir p1 + wulffWalkLength L p2 • wulffPolyDir p2 +
            wulffWalkLength L p3 • wulffPolyDir p3) +
        (wulffWalkLength L p1 * wulffWalkLength L p2 *
            wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p2) +
          wulffWalkLength L p1 * wulffWalkLength L p3 *
            wulffPolyCross (wulffPolyDir p1) (wulffPolyDir p3) +
          wulffWalkLength L p2 * wulffWalkLength L p3 *
            wulffPolyCross (wulffPolyDir p2) (wulffPolyDir p3)) := by
  obtain ⟨P, Q, hPQ, hS, hsM, hlM⟩ := wk_merge b0 L hL
  have hmem : ∀ e ∈ Q ++ P, e ∈ L ∧ wulffPolyDir e.1 ≠ wulffPolyDir b0 := fun e he =>
    hPQ e (List.mem_append.mpr (List.mem_append.mp he).symm)
  obtain ⟨hR1, hR2⟩ := wk_half p1 p2 p3 h12 h13 h23 d12 d13 d23 (Q ++ P)
    (fun e he => hL e (hmem e he).1)
    (fun e he => (hD e (hmem e he).1).resolve_left (hmem e he).2)
  have hl : ∀ φ, wulffPolyDir b0 ≠ wulffPolyDir φ →
      wulffWalkLength (Q ++ P) φ = wulffWalkLength L φ := by
    intro φ hφ
    have h := hlM φ
    rw [wk_len_append, wk_len_cons] at h
    dsimp only at h
    rw [ite_eq_right hφ] at h
    rw [wk_len_append]
    linarith
  rw [hl p1 d01, hl p2 d02, hl p3 d03] at hR1 hR2
  have hrot := wkS_rotate P ((b0, wulffWalkLength L b0) :: Q) (hsM.trans hsum)
  rw [List.cons_append, wkS_cons] at hrot
  have hsR : wulffWalkSum (P ++ (b0, wulffWalkLength L b0) :: Q) =
      wulffWalkLength L b0 • wulffPolyDir b0 + wulffWalkSum (Q ++ P) := by
    rw [wk_sum_append, wk_sum_cons, wk_sum_append]
    simp only [wulffWalkVec]
    abel
  rw [hR1] at hsR hrot
  simp only [wulffWalkVec] at hrot
  exact ⟨hsR.symm.trans (hsM.trans hsum), by linarith⟩

/-! ### Angle bookkeeping -/

private theorem wk_gaps_lt : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) → ∀ y ∈ l, x < y
  | _, [], _, y, hy => by simp at hy
  | x, b :: l, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1.1
    · exact lt_trans h.1.1 (wk_gaps_lt b l h.2 y hy)

private theorem wk_mem_le_last : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) →
    ∀ y ∈ x :: l, y ≤ wulffPolyLast x l
  | x, [], _, y, hy => by
    rw [List.mem_singleton] at hy
    rw [hy]
    exact le_refl _
  | x, b :: l, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans h.1.1.le (gaps_le_last l b h.2)
    · exact wk_mem_le_last b l h.2 y hy

private theorem wk_gaps_tail : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) → WulffPolyGaps l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

private theorem wk_pairwise_lt : ∀ l : List ℝ, WulffPolyGaps l → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: l, h => List.Pairwise.cons (wk_gaps_lt x l h) (wk_pairwise_lt l (wk_gaps_tail x l h))

/-- Admissible angles give pairwise distinct directions. -/
private theorem wk_dirs_pairwise (T : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) :
    T.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1) := by
  rcases T with _ | ⟨t0, T⟩
  · exact List.Pairwise.nil
  · simp only [List.map_cons, WulffPolyAngles] at hA
    obtain ⟨hg, -, hspan⟩ := hA
    have hpw := wk_pairwise_lt ((t0 :: T).map Prod.fst) hg
    rw [List.pairwise_map] at hpw
    have hlo : ∀ s ∈ t0 :: T, t0.1 ≤ s.1 := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact le_refl _
      · exact (wk_gaps_lt _ _ hg s.1 (List.mem_map.mpr ⟨s, hs, rfl⟩)).le
    have hhi : ∀ s ∈ t0 :: T, s.1 ≤ wulffPolyLast t0.1 (T.map Prod.fst) := fun s hs =>
      wk_mem_le_last _ _ hg s.1 (List.mem_map.mpr ⟨s, hs, rfl⟩)
    refine hpw.imp_of_mem (fun {s t} hs ht hst => wk_dir_ne hst ?_)
    linarith [hlo s hs, hhi t ht]

/-! ### The induction on the number of directions -/

/-- The rearrangement claim for a sorted direction list `T` (lengths in the `x` slot). -/
private def WkClaim (T : List (ℝ × ℝ × ℝ)) : Prop :=
  ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
    (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
    (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
    wkS L ≤ wulffPolyMixed (wulffPolyDiagX T)

private theorem wk_claim_cut (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hD : (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post).Pairwise
      (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1))
    (hIH : WkClaim (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) :
    WkClaim (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) := by
  intro L hL hdir hlen hsum
  rw [List.pairwise_append] at hD
  obtain ⟨-, hD2, hD3⟩ := hD
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hD2
  obtain ⟨⟨hab, hac, hapost⟩, ⟨hbc, hbpost⟩, hcpost, -⟩ := hD2
  have hother : ∀ t ∈ pre ++ post, wulffPolyDir t.1 ≠ wulffPolyDir a ∧
      wulffPolyDir t.1 ≠ wulffPolyDir b ∧ wulffPolyDir t.1 ≠ wulffPolyDir c := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨hD3 t ht (a, xa, ya) (by simp), hD3 t ht (b, xb, yb) (by simp),
        hD3 t ht (c, xc, yc) (by simp)⟩
    · exact ⟨(hapost t ht).symm, (hbpost t ht).symm, (hcpost t ht).symm⟩
  have hb_len : wulffWalkLength L b = xb := hlen (b, xb, yb) (by simp)
  have hxb : 0 ≤ xb := hb_len ▸ wk_len_nonneg b L hL
  obtain ⟨P, Q, hPQ, hS, hsM, hlM⟩ := wk_merge b L hL
  rw [hb_len] at hS hsM hlM
  obtain ⟨hcS, hcsum⟩ := wk_cut P Q a b c xb α β hcos hsin
  have hlen' : ∀ φ, wulffWalkLength (P ++ (a, α * xb) :: (c, β * xb) :: Q) φ =
      wulffWalkLength L φ - (if wulffPolyDir b = wulffPolyDir φ then xb else 0) +
        (if wulffPolyDir a = wulffPolyDir φ then α * xb else 0) +
        (if wulffPolyDir c = wulffPolyDir φ then β * xb else 0) := by
    intro φ
    have h := hlM φ
    simp only [wk_len_append, wk_len_cons] at h ⊢
    linarith
  have hdirPQ : ∀ e ∈ P ++ Q, ∃ t ∈ pre ++ (a, xa + α * xb, ya + α * yb) ::
      (c, xc + β * xb, yc + β * yb) :: post, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨heL, heb⟩ := hPQ e he
    obtain ⟨t, ht, hdt⟩ := hdir e heL
    simp only [List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | rfl | rfl | ht
    · exact ⟨t, by simp [ht], hdt⟩
    · exact ⟨(a, xa + α * xb, ya + α * yb), by simp, hdt⟩
    · exact absurd hdt heb
    · exact ⟨(c, xc + β * xb, yc + β * yb), by simp, hdt⟩
    · exact ⟨t, by simp [ht], hdt⟩
  have hIH' := hIH (P ++ (a, α * xb) :: (c, β * xb) :: Q)
    (by
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | rfl | he
      · exact hL e (hPQ e (List.mem_append.mpr (Or.inl he))).1
      · exact mul_nonneg hα hxb
      · exact mul_nonneg hβ hxb
      · exact hL e (hPQ e (List.mem_append.mpr (Or.inr he))).1)
    (by
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | rfl | he
      · exact hdirPQ e (List.mem_append.mpr (Or.inl he))
      · exact ⟨(a, xa + α * xb, ya + α * yb), by simp, rfl⟩
      · exact ⟨(c, xc + β * xb, yc + β * yb), by simp, rfl⟩
      · exact hdirPQ e (List.mem_append.mpr (Or.inr he)))
    (by
      intro t ht
      rw [hlen' t.1]
      simp only [List.mem_append, List.mem_cons] at ht
      rcases ht with ht | rfl | rfl | ht
      · obtain ⟨h1, h2, h3⟩ := hother t (List.mem_append.mpr (Or.inl ht))
        rw [ite_eq_right (fun h => h2 h.symm), ite_eq_right (fun h => h1 h.symm), ite_eq_right (fun h => h3 h.symm),
          hlen t (by simp [ht])]
        ring
      · dsimp only
        rw [ite_eq_right (fun h => hab h.symm), ite_eq_left rfl, ite_eq_right (fun h => hac h.symm),
          hlen (a, xa, ya) (by simp)]
        ring
      · dsimp only
        rw [ite_eq_right hbc, ite_eq_right hac, ite_eq_left rfl, hlen (c, xc, yc) (by simp)]
        ring
      · obtain ⟨h1, h2, h3⟩ := hother t (List.mem_append.mpr (Or.inr ht))
        rw [ite_eq_right (fun h => h2 h.symm), ite_eq_right (fun h => h1 h.symm), ite_eq_right (fun h => h3 h.symm),
          hlen t (by simp [ht])]
        ring)
    (by rw [hcsum, hsM, hsum])
  have hT : wulffPolyDiagX (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) =
      wulffPolyDiagX pre ++ (a, xa, xa) :: (b, xb, xb) :: (c, xc, xc) :: wulffPolyDiagX post := by
    simp [wulffPolyDiagX]
  have hT' : wulffPolyDiagX (pre ++ (a, xa + α * xb, ya + α * yb) ::
        (c, xc + β * xb, yc + β * yb) :: post) =
      wulffPolyDiagX pre ++ (a, xa + α * xb, xa + α * xb) ::
        (c, xc + β * xb, xc + β * xb) :: wulffPolyDiagX post := by
    simp [wulffPolyDiagX]
  have hmc := mixed_cut (wulffPolyDiagX pre) (wulffPolyDiagX post) a b c xa xa xb xb xc xc α β
    hcos hsin
  rw [hT]
  rw [hT'] at hIH'
  linarith

private theorem wk_tri (a0 a1 a2 x0 y0 x1 y1 x2 y2 : ℝ) (h01 : a0 < a1) (h12 : a1 < a2)
    (g12 : a2 - a1 < π) (s2 : a2 - a0 < 2 * π) :
    WkClaim [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] := by
  intro L hL hdir hlen hsum
  have d01 := wk_dir_ne h01 (by linarith)
  have d02 := wk_dir_ne (by linarith : a0 < a2) s2
  have d12 := wk_dir_ne h12 (by linarith [pi_pos])
  have d1m := wk_dir_ne (by linarith : a1 < (a1 + a2) / 2) (by linarith [pi_pos])
  have dm2 := wk_dir_ne (by linarith : (a1 + a2) / 2 < a2) (by linarith [pi_pos])
  have d0m := wk_dir_ne (by linarith : a0 < (a1 + a2) / 2) (by linarith)
  have hm : wulffWalkLength L ((a1 + a2) / 2) = 0 := by
    refine wk_len_zero _ L (fun e he => ?_)
    obtain ⟨t, ht, hdt⟩ := hdir e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rw [hdt]
    · exact d0m
    · exact d1m
    · exact dm2.symm
  have hD : ∀ e ∈ L, wulffPolyDir e.1 = wulffPolyDir a0 ∨ wulffPolyDir e.1 = wulffPolyDir a1 ∨
      wulffPolyDir e.1 = wulffPolyDir ((a1 + a2) / 2) ∨ wulffPolyDir e.1 = wulffPolyDir a2 := by
    intro e he
    obtain ⟨t, ht, hdt⟩ := hdir e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl hdt
    · exact Or.inr (Or.inl hdt)
    · exact Or.inr (Or.inr (Or.inr hdt))
  obtain ⟨-, hB⟩ := wk_base a0 a1 ((a1 + a2) / 2) a2
    (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    d1m d12 dm2 d01 d0m d02 L hL hD hsum
  have l0 : wulffWalkLength L a0 = x0 := hlen (a0, x0, y0) (by simp)
  have l1 : wulffWalkLength L a1 = x1 := hlen (a1, x1, y1) (by simp)
  have l2 : wulffWalkLength L a2 = x2 := hlen (a2, x2, y2) (by simp)
  rw [hm, l0, l1, l2] at hB
  refine le_trans hB (le_of_eq ?_)
  simp only [diagX_cons, diagX_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil, wulffPolyCross,
    wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero]
  ring

private theorem wk_quad (a0 a1 a2 a3 x0 y0 x1 y1 x2 y2 x3 y3 : ℝ) (h01 : a0 < a1)
    (g01 : a1 - a0 < π) (h12 : a1 < a2) (g12 : a2 - a1 < π) (h23 : a2 < a3) (g23 : a3 - a2 < π)
    (_s1 : π < a3 - a0) (s2 : a3 - a0 < 2 * π) :
    WkClaim [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2), (a3, x3, y3)] := by
  intro L hL hdir hlen hsum
  have d01 := wk_dir_ne h01 (by linarith)
  have d02 := wk_dir_ne (by linarith : a0 < a2) (by linarith)
  have d03 := wk_dir_ne (by linarith : a0 < a3) s2
  have d12 := wk_dir_ne h12 (by linarith)
  have d13 := wk_dir_ne (by linarith : a1 < a3) (by linarith)
  have d23 := wk_dir_ne h23 (by linarith)
  have l0 : wulffWalkLength L a0 = x0 := hlen (a0, x0, y0) (by simp)
  have l1 : wulffWalkLength L a1 = x1 := hlen (a1, x1, y1) (by simp)
  have l2 : wulffWalkLength L a2 = x2 := hlen (a2, x2, y2) (by simp)
  have l3 : wulffWalkLength L a3 = x3 := hlen (a3, x3, y3) (by simp)
  have hT : ∀ e ∈ L, wulffPolyDir e.1 = wulffPolyDir a0 ∨ wulffPolyDir e.1 = wulffPolyDir a1 ∨
      wulffPolyDir e.1 = wulffPolyDir a2 ∨ wulffPolyDir e.1 = wulffPolyDir a3 := by
    intro e he
    obtain ⟨t, ht, hdt⟩ := hdir e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl hdt
    · exact Or.inr (Or.inl hdt)
    · exact Or.inr (Or.inr (Or.inl hdt))
    · exact Or.inr (Or.inr (Or.inr hdt))
  by_cases hc : a3 - a1 ≤ π
  · obtain ⟨-, hB⟩ := wk_base a0 a1 a2 a3
      (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) hc)
      (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      d12 d13 d23 d01 d02 d03 L hL hT hsum
    rw [l0, l1, l2, l3] at hB
    refine le_trans hB (le_of_eq ?_)
    simp only [diagX_cons, diagX_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil, wulffPolyCross,
      wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    ring
  · have hc' : π < a3 - a1 := not_le.mp hc
    obtain ⟨hC, hB⟩ := wk_base a2 a3 a0 a1
      (by rw [wk_cross_dir, ← sin_add_two_pi]
          exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (by rw [wk_cross_dir, ← sin_add_two_pi]
          exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (by rw [wk_cross_dir]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      d03.symm d13.symm d01 d23 d02.symm d12.symm L hL
      (fun e he => by rcases hT e he with h | h | h | h <;> simp [h])
      hsum
    rw [l0, l1, l2, l3] at hB hC
    have hx := congrArg Prod.fst hC
    have hy := congrArg Prod.snd hC
    simp only [wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at hx hy
    refine le_trans hB (le_of_eq ?_)
    simp only [diagX_cons, diagX_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil, wulffPolyCross,
      wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    linear_combination (-2 * (x0 * cos a0 + x1 * cos a1)) * hy +
      (2 * (x0 * sin a0 + x1 * sin a1)) * hx

private theorem wk_aux : ∀ (n : ℕ) (T : List (ℝ × ℝ × ℝ)), T.length ≤ n →
    WulffPolyAngles (T.map Prod.fst) → WkClaim T := by
  intro n
  induction n with
  | zero =>
    intro T hlen hA
    rcases T with _ | ⟨t, T⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp at hlen
  | succ n ih =>
    intro T hlen hA
    have hD := wk_dirs_pairwise T hA
    rcases T with _ | ⟨⟨a0, x0, y0⟩, _ | ⟨⟨a1, x1, y1⟩, _ | ⟨⟨a2, x2, y2⟩, _ | ⟨⟨a3, x3, y3⟩,
      _ | ⟨⟨a4, x4, y4⟩, rest⟩⟩⟩⟩⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, wulffPolyLast] at hA
      linarith [hA.2.1, pi_pos]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      linarith [hA.1.1.2, hA.2.1]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, -⟩, ⟨h12, g12⟩, -⟩, -, s2⟩ := hA
      exact wk_tri a0 a1 a2 x0 y0 x1 y1 x2 y2 h01 h12 g12 s2
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, -⟩, s1, s2⟩ := hA
      exact wk_quad a0 a1 a2 a3 x0 y0 x1 y1 x2 y2 x3 y3 h01 g01 h12 g12 h23 g23 s1 s2
    · simp only [List.map_cons, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩ := hA
      have hlast := gaps_le_last (rest.map Prod.fst) a4 hrest
      by_cases c1 : a2 - a0 < π
      · obtain ⟨α, β, hcos, hsin, hα, hβ⟩ := wk_dir_between (by linarith : a0 < a1) h12 c1
        exact wk_claim_cut [] ((a3, x3, y3) :: (a4, x4, y4) :: rest) a0 a1 a2 x0 y0 x1 y1 x2 y2
          α β hcos hsin hα hβ hD (ih _
            (by simp only [List.length_cons, List.nil_append] at hlen ⊢; omega)
            (by
              simp only [List.nil_append, List.map_cons, WulffPolyAngles, WulffPolyGaps,
                wulffPolyLast]
              exact ⟨⟨⟨by linarith, c1⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩))
      by_cases c3 : a4 - a2 < π
      · obtain ⟨α, β, hcos, hsin, hα, hβ⟩ := wk_dir_between h23 h34 c3
        exact wk_claim_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4
          α β hcos hsin hα hβ hD (ih _
            (by simp only [List.length_cons, List.nil_append, List.cons_append] at hlen ⊢; omega)
            (by
              simp only [List.cons_append, List.nil_append, List.map_cons, WulffPolyAngles,
                WulffPolyGaps, wulffPolyLast]
              exact ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨by linarith, c3⟩, hrest⟩, s1, s2⟩))
      exfalso
      linarith

/-! ### Closure of the sorted polygon -/

private theorem wk_match_zero (e : ℝ × ℝ) : ∀ T : List (ℝ × ℝ × ℝ),
    (∀ t ∈ T, wulffPolyDir e.1 ≠ wulffPolyDir t.1) →
    (T.map fun t => (if wulffPolyDir e.1 = wulffPolyDir t.1 then e.2 else 0) •
      wulffPolyDir t.1).sum = 0
  | [], _ => by simp
  | t :: T, h => by
    rw [List.map_cons, List.sum_cons, ite_eq_right (h t (by simp)), zero_smul, zero_add,
      wk_match_zero e T (fun s hs => h s (by simp [hs]))]

private theorem wk_match (e : ℝ × ℝ) : ∀ T : List (ℝ × ℝ × ℝ),
    T.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1) →
    (∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
    (T.map fun t => (if wulffPolyDir e.1 = wulffPolyDir t.1 then e.2 else 0) •
      wulffPolyDir t.1).sum = wulffWalkVec e
  | [], _, ⟨_, ht, _⟩ => by simp at ht
  | t :: T, hP, ⟨s, hs, hes⟩ => by
    rw [List.pairwise_cons] at hP
    rw [List.map_cons, List.sum_cons]
    by_cases h : wulffPolyDir e.1 = wulffPolyDir t.1
    · rw [ite_eq_left h, wk_match_zero e T (fun s hs h' => hP.1 s hs (h.symm.trans h')), add_zero]
      simp only [wulffWalkVec, h]
    · rw [ite_eq_right h, zero_smul, zero_add]
      refine wk_match e T hP.2 ⟨s, ?_, hes⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact absurd hes h
      · exact hs

private theorem wk_sum_decomp (T : List (ℝ × ℝ × ℝ))
    (hP : T.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1)) :
    ∀ L : List (ℝ × ℝ), (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      wulffWalkSum L = (T.map fun t => wulffWalkLength L t.1 • wulffPolyDir t.1).sum
  | [], _ => by simp [wk_sum_nil, wk_len_nil]
  | e :: L, h => by
    rw [wk_sum_cons, wk_sum_decomp T hP L (fun f hf => h f (by simp [hf])),
      ← wk_match e T hP (h e (by simp)), ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [wk_len_cons, add_smul]

/-! ### Main results -/

/-- **Rearrangement inequality for closed walks.** A closed polygonal walk with nonnegative edge
lengths and edges in the admissible facet directions of `T`, whose total length in each direction
`dᵢ` is `xᵢ`, has signed area at most that of the convex polygon with edge lengths `xᵢ` (its edges
sorted by angle); that polygon closes. -/
theorem wulff_walk_area_le (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    wulffPolyXSum T = 0 ∧
      wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v' (wulffPolyEdgesX T) := by
  have hP := wk_dirs_pairwise T hA
  have hX : wulffPolyXSum T = 0 := by
    calc wulffPolyXSum T = (T.map fun t => wulffWalkLength L t.1 • wulffPolyDir t.1).sum := by
          unfold wulffPolyXSum
          congr 1
          exact List.map_congr_left (fun t ht => by rw [hlen t ht])
      _ = wulffWalkSum L := (wk_sum_decomp T hP L hdir).symm
      _ = 0 := hclosed
  refine ⟨hX, ?_⟩
  rw [wk_shoelace, hclosed, wulffPolyShoelace_eq_mixed v' T hX]
  simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_add]
  exact wk_aux T.length T le_rfl hA L hL hdir hlen hclosed

private theorem wk_energy_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) :
    wulffWalkEnergy w T L = wulffPolyEnergy w T := by
  have hm : T.map (fun t => wulffWalkLength L t.1) = T.map (fun t => t.2.1) :=
    List.map_congr_left hlen
  unfold wulffWalkEnergy wulffPolyEnergy
  rw [hm]

/-- **Wulff inequality for closed walks.** `(2A(walk)) (2A(W)) ≤ E(walk)²`, where `E(walk)` is the
crystalline energy of the walk computed with the support numbers of `W`. -/
theorem wulff_walk_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T)) :
    wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffWalkEnergy w T L ^ 2 := by
  obtain ⟨hX, hle⟩ := wulff_walk_area_le v v T L hA hL hdir hlen hclosed
  have h := wulff_polygon_energy_sq v v' w T hA hX hY hW
  rw [wk_energy_eq w T L hlen]
  exact le_trans (mul_le_mul_of_nonneg_right hle hW.le) h

private theorem wk_energy_nonneg (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hx : ∀ t ∈ T, 0 ≤ t.2.1) (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    0 ≤ wulffPolyEnergy w T := by
  induction T generalizing w with
  | nil => simp [wulffPolyEnergy, wulffPolySupport]
  | cons t T ih =>
    have hc : wulffPolyEnergy w (t :: T) = wulffPolyCross w (wulffPolyDir t.1) * t.2.1 +
        wulffPolyEnergy (w + t.2.2 • wulffPolyDir t.1) T := by
      simp [wulffPolyEnergy, wulffPolySupport]
    rw [hc]
    have h1 : 0 ≤ wulffPolyCross w (wulffPolyDir t.1) := hγ _ (by simp [wulffPolySupport])
    have h2 : 0 ≤ t.2.1 := hx t (by simp)
    have h3 := ih (w + t.2.2 • wulffPolyDir t.1) (fun s hs => hx s (by simp [hs]))
      (fun g hg => hγ g (by simp [wulffPolySupport, hg]))
    exact add_nonneg (mul_nonneg h1 h2) h3

/-- **Wulff minimality among closed walks of equal area.** A closed walk (convex or not, any edge
order) with edges in the facet directions and the area of `W` has crystalline energy at least that
of `W`, provided the support numbers of `W` are nonnegative. -/
theorem wulff_walk_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hArea : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffWalkEnergy w T L := by
  have hsq := wulff_walk_energy_sq v v' w T L hA hL hdir hlen hclosed hY hW
  have hx : ∀ t ∈ T, 0 ≤ t.2.1 := fun t ht => by
    rw [← hlen t ht]; exact wk_len_nonneg t.1 L hL
  have hE := wk_energy_eq w T L hlen
  have hE0 := wk_energy_nonneg w T hx hγ
  have hYd : wulffPolyXSum (wulffPolyDiagY T) = 0 := (xsum_diagY T).trans hY
  have hEW : wulffPolyEnergy w (wulffPolyDiagY T) = wulffPolyShoelace v' (wulffPolyEdgesY T) := by
    rw [energy_eq, hYd, swap_diagY, edgesY_eq, wulffPolyShoelace_eq_mixed v' _ hYd, diagX_diagY]
    simp [wulffPolyCross]
  rw [hEW, hE]
  rw [hArea, hE] at hsq
  nlinarith

end Coelestis.Surface
