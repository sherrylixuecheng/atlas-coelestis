import Coelestis.Surface.WulffRunBoundedStability

/-!
# SF-09 · Run-free estimates for nearly optimal facet walks

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffRearrangementStability`: an
admissible facet list `T`, a closed walk `L = [(ψₖ, ℓₖ)]` with `ℓₖ ≥ 0`, edges in the facet
directions and per-direction lengths `xᵢ`; `S(L)` its shoelace sum (twice its signed area), `Q(x)` the
shoelace sum of its convex rearrangement and `δ = Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). Rounds 18–19 bound
the shape of `L` through `δ`, but with constants that grow with the number `N` of edges
(`E_K(L) ≤ S + Nδ/2`, `wulff_walk_hull_energy_gap`) or under a bound on `N` (`wulff_walk_runbounded_hull_stable`/`wulff_walk_runbounded_vertex_near_boundary`). Walks coming from inscribed
polygons of curves with curved arcs have unboundedly many runs, so this module proves estimates in
which `N` does not occur.

**Results.**
* `wulff_walk_direction_moment_gap` (per-direction reinsertion): for every angle `φ`, `d = d(φ)`,
  and every vertex `u`, `2 (X_φ ⟨u⟩ − ∑_{ψₖ ∥ d} ℓₖ ⟨pₖ⟩) ≤ δ`, where `⟨p⟩ = p × d`, `pₖ` is the
  start vertex of edge `k` and `X_φ` the total length in direction `d`. Equivalently, the edges in
  direction `d` lie, in the `ℓ`-weighted mean, within `δ / (2X_φ)` of the supporting line of the
  vertex set with normal `n(φ)`.
* `wulff_walk_hull_energy_gap_facets`: with `K` the vertex hull,
  `S(L) ≤ E_K(L) ≤ S(L) + |T| δ / 2`; the number of facets `|T|` replaces the number of edges of
  `wulff_walk_hull_energy_gap`.
* `wulff_walk_runfree_vertex_slack`: for every `η > 0` and every vertex `u`, either all vertices are
  within `η` of `u`, or there is `b` with `‖b‖ > η` and `(w − u) × b ≤ δ/2 + 2η‖b‖` for every
  vertex `w`; i.e. `u` lies within `δ/(2η) + 2η` (choose `η = √δ / 2`: within `2√δ`) of a supporting
  line of the vertex set. No inward excursion of depth `≫ √δ` is possible, whatever the number of
  edges.
* `wulff_walk_merge_run` (helper, unnumbered): merging two consecutive edges of one direction keeps
  the shoelace sum, the edge sum, the per-direction lengths and the vertex hull.

**Assumptions.** Exactly those of `wulff_walk_area_le` (admissible `T`, `ℓₖ ≥ 0`, edges in facet directions,
per-direction lengths `xᵢ`, `L` closed); no bound on the number of edges or runs, no length bound,
no area floor.

**Not covered.** Hausdorff closeness of the vertex hull `K` to a translate `c + R(L)` of the convex
rearrangement uniformly in the number of edges (the run-free form of `wulff_walk_runbounded_hull_stable`): it needs in addition a
lower bound `2|K| ≥ S(L) − f(δ)` (a quantitative fan/winding bound) and Minkowski stability for the
circumscribed facet polygon of `K` against `R(L)` (`wulff_polygon_minkowski_stability` applies to it once its lengths are
identified). See the round-20 report.

**Proof sketch.** Write `F` for the edges not parallel to `d`. By induction,
`S(L) = S(F) + 2 ∑_{ψₖ ∥ d} ℓₖ ⟨pₖ⟩ − X_φ ⟨v + ∑F⟩`, and the heights `⟨pₖ⟩` depend only on the
`F`-edges before `k`. Reinserting all `d`-edges as one edge of length `X_φ` at the `F`-position of
`u` keeps the per-direction lengths and closedness, so `wulff_walk_area_le` bounds the new shoelace sum by `Q(x)`;
the difference is `2 (X_φ ⟨u⟩ − ∑ ℓₖ ⟨pₖ⟩)`. Summing over the facets, with `u` a maximising vertex
and the half-plane bound for the hull, gives the energy gap. For the vertex slack rotate the closed
walk to start at `u`, take the first vertex `w₀` with `‖w₀ − u‖ > η`, put `b = w₀ − u`, and apply the
block bound (round 18) to the block from `u` to `w₀` and each later block.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set

/-! ### List helpers -/

private theorem wrf_sum_nil : wulffWalkSum [] = 0 := by simp [wulffWalkSum, wulffWalkEdges]

private theorem wrf_sum_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkSum (e :: L) = wulffWalkVec e + wulffWalkSum L := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wrf_edges_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkEdges (e :: L) = wulffWalkVec e :: wulffWalkEdges L := rfl

private theorem wrf_len_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) (φ : ℝ) :
    wulffWalkLength (e :: L) φ =
      (if wulffPolyDir e.1 = wulffPolyDir φ then e.2 else 0) + wulffWalkLength L φ := by
  simp [wulffWalkLength]

private theorem wrf_len_append (A B : List (ℝ × ℝ)) (φ : ℝ) :
    wulffWalkLength (A ++ B) φ = wulffWalkLength A φ + wulffWalkLength B φ := by
  simp [wulffWalkLength]

private theorem wrf_len_nonneg (φ : ℝ) :
    ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) → 0 ≤ wulffWalkLength L φ
  | [], _ => by simp [wulffWalkLength]
  | e :: L, h => by
    rw [wrf_len_cons]
    have h1 := wrf_len_nonneg φ L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := h e List.mem_cons_self
    split_ifs <;> linarith

private theorem wrf_sh_append (w : ℝ × ℝ) (E F : List (ℝ × ℝ)) :
    wulffPolyShoelace w (E ++ F) = wulffPolyShoelace w E + wulffPolyShoelace (w + E.sum) F := by
  induction E generalizing w with
  | nil => simp [wulffPolyShoelace]
  | cons e E ih =>
    rw [List.cons_append, wulffPolyShoelace, wulffPolyShoelace, ih, List.sum_cons,
      ← add_assoc w e E.sum]
    ring

private theorem wrf_head (w : ℝ × ℝ) (L : List (ℝ × ℝ)) : w ∈ wulffWalkVerts w L := by
  cases L <;> simp [wulffWalkVerts]

private theorem wrf_verts_app_sub : ∀ (A B : List (ℝ × ℝ)) (w x : ℝ × ℝ),
    x ∈ wulffWalkVerts w (A ++ B) →
      x ∈ wulffWalkVerts w A ∨ x ∈ wulffWalkVerts (w + wulffWalkSum A) B
  | [], B, w, x, h => by
    right
    rwa [wrf_sum_nil, add_zero]
  | a :: A, B, w, x, h => by
    simp only [List.cons_append, wulffWalkVerts, List.mem_cons] at h
    rcases h with h | h
    · left
      rw [h]
      exact wrf_head _ _
    · rcases wrf_verts_app_sub A B _ x h with h | h
      · left
        simp only [wulffWalkVerts, List.mem_cons]
        exact Or.inr h
      · right
        rwa [wrf_sum_cons, ← add_assoc]

private theorem wrf_verts_left : ∀ (A B : List (ℝ × ℝ)) (w x : ℝ × ℝ),
    x ∈ wulffWalkVerts w A → x ∈ wulffWalkVerts w (A ++ B)
  | [], B, w, x, h => by
    simp only [wulffWalkVerts, List.mem_singleton] at h
    rw [h, List.nil_append]
    exact wrf_head _ _
  | a :: A, B, w, x, h => by
    simp only [wulffWalkVerts, List.mem_cons, List.cons_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (wrf_verts_left A B _ x h)

private theorem wrf_verts_right : ∀ (A B : List (ℝ × ℝ)) (w x : ℝ × ℝ),
    x ∈ wulffWalkVerts (w + wulffWalkSum A) B → x ∈ wulffWalkVerts w (A ++ B)
  | [], B, w, x, h => by
    rwa [wrf_sum_nil, add_zero] at h
  | a :: A, B, w, x, h => by
    simp only [List.cons_append, wulffWalkVerts, List.mem_cons]
    right
    apply wrf_verts_right A B
    rwa [wrf_sum_cons, ← add_assoc] at h

private theorem wrf_cross_le (a b : ℝ × ℝ) : wulffPolyCross a b ≤ 2 * ‖a‖ * ‖b‖ := by
  have h1 : |a.1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_fst_le a
  have h2 : |a.2| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_snd_le a
  have h3 : |b.1| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_fst_le b
  have h4 : |b.2| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_snd_le b
  have e1 : a.1 * b.2 ≤ ‖a‖ * ‖b‖ := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul h1 h4 (abs_nonneg _) (norm_nonneg _))
  have e2 : -(a.2 * b.1) ≤ ‖a‖ * ‖b‖ := (neg_le_abs _).trans
    (by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _))
  unfold wulffPolyCross
  linarith

/-! ### The moment of the edges in one direction -/

/-- Proof-only: `∑_{ψₖ ∥ d(φ)} ℓₖ (pₖ × d(φ))`, `pₖ` the start vertex of edge `k`. -/
private noncomputable def wrfMom (φ : ℝ) (w : ℝ × ℝ) (L : List (ℝ × ℝ)) : ℝ :=
  ((L.zip (wulffWalkVerts w L)).map fun q =>
    if wulffPolyDir q.1.1 = wulffPolyDir φ then q.1.2 * wulffPolyCross q.2 (wulffPolyDir φ)
    else 0).sum

/-- Proof-only: the edges of `L` not parallel to `d(φ)`. -/
private noncomputable def wrfF (φ : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.filter fun e => wulffPolyDir e.1 ≠ wulffPolyDir φ

private theorem wrfMom_nil (φ : ℝ) (w : ℝ × ℝ) : wrfMom φ w [] = 0 := by
  simp [wrfMom]

private theorem wrfMom_cons (φ : ℝ) (w : ℝ × ℝ) (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wrfMom φ w (e :: L) =
      (if wulffPolyDir e.1 = wulffPolyDir φ then e.2 * wulffPolyCross w (wulffPolyDir φ) else 0) +
        wrfMom φ (w + wulffWalkVec e) L := by
  simp [wrfMom, wulffWalkVerts]

private theorem wrfMom_append (φ : ℝ) (A B : List (ℝ × ℝ)) :
    ∀ w : ℝ × ℝ, wrfMom φ w (A ++ B) = wrfMom φ w A + wrfMom φ (w + wulffWalkSum A) B := by
  induction A with
  | nil => intro w; rw [List.nil_append, wrfMom_nil, wrf_sum_nil, add_zero, zero_add]
  | cons e A ih =>
    intro w
    rw [List.cons_append, wrfMom_cons, wrfMom_cons, ih, wrf_sum_cons, add_assoc w]
    ring

private theorem wrfMom_shift (φ : ℝ) (c : ℝ × ℝ) :
    ∀ (L : List (ℝ × ℝ)) (w : ℝ × ℝ),
      wrfMom φ (w + c) L = wrfMom φ w L + wulffWalkLength L φ * wulffPolyCross c (wulffPolyDir φ)
  | [], w => by simp [wrfMom_nil, wulffWalkLength]
  | e :: L, w => by
    rw [wrfMom_cons, wrfMom_cons, show w + c + wulffWalkVec e = (w + wulffWalkVec e) + c by abel,
      wrfMom_shift φ c L, wrf_len_cons]
    split_ifs
    · simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
      ring
    · ring

private theorem wrfF_cons_pos (φ : ℝ) (e : ℝ × ℝ) (L : List (ℝ × ℝ))
    (h : wulffPolyDir e.1 = wulffPolyDir φ) : wrfF φ (e :: L) = wrfF φ L := by
  simp [wrfF, h]

private theorem wrfF_cons_neg (φ : ℝ) (e : ℝ × ℝ) (L : List (ℝ × ℝ))
    (h : ¬ wulffPolyDir e.1 = wulffPolyDir φ) : wrfF φ (e :: L) = e :: wrfF φ L := by
  simp [wrfF, h]

private theorem wrfF_append (φ : ℝ) (A B : List (ℝ × ℝ)) :
    wrfF φ (A ++ B) = wrfF φ A ++ wrfF φ B := by
  simp [wrfF, List.filter_append]

private theorem wrfF_mem (φ : ℝ) (L : List (ℝ × ℝ)) (e : ℝ × ℝ) (h : e ∈ wrfF φ L) : e ∈ L :=
  List.mem_of_mem_filter h

private theorem wrfF_idem (φ : ℝ) (L : List (ℝ × ℝ)) : wrfF φ (wrfF φ L) = wrfF φ L := by
  simp [wrfF, List.filter_filter]

private theorem wrfMom_F (φ : ℝ) : ∀ (L : List (ℝ × ℝ)) (w : ℝ × ℝ), wrfMom φ w (wrfF φ L) = 0
  | [], w => by simp [wrfF, wrfMom_nil]
  | e :: L, w => by
    by_cases h : wulffPolyDir e.1 = wulffPolyDir φ
    · rw [wrfF_cons_pos φ e L h, wrfMom_F φ L w]
    · rw [wrfF_cons_neg φ e L h, wrfMom_cons, ite_eq_right h, zero_add, wrfMom_F φ L]

private theorem wrf_len_F (φ ψ : ℝ) : ∀ L : List (ℝ × ℝ),
    wulffWalkLength L ψ = wulffWalkLength (wrfF φ L) ψ +
      (if wulffPolyDir φ = wulffPolyDir ψ then wulffWalkLength L φ else 0)
  | [] => by simp [wrfF, wulffWalkLength]
  | e :: L => by
    by_cases h : wulffPolyDir e.1 = wulffPolyDir φ
    · rw [wrfF_cons_pos φ e L h, wrf_len_cons, wrf_len_cons e L φ, wrf_len_F φ ψ L, h,
        ite_eq_left rfl]
      split_ifs <;> ring
    · rw [wrfF_cons_neg φ e L h, wrf_len_cons, wrf_len_cons, wrf_len_cons e L φ, ite_eq_right h,
        zero_add, wrf_len_F φ ψ L]
      ring

private theorem wrf_sum_F (φ : ℝ) : ∀ L : List (ℝ × ℝ),
    wulffWalkSum L = wulffWalkSum (wrfF φ L) + wulffWalkLength L φ • wulffPolyDir φ
  | [] => by simp [wrfF, wulffWalkLength, wrf_sum_nil]
  | e :: L => by
    by_cases h : wulffPolyDir e.1 = wulffPolyDir φ
    · rw [wrfF_cons_pos φ e L h, wrf_sum_cons, wrf_len_cons, ite_eq_left h, wrf_sum_F φ L, add_smul]
      simp only [wulffWalkVec, h]
      abel
    · rw [wrfF_cons_neg φ e L h, wrf_sum_cons, wrf_sum_cons, wrf_len_cons, ite_eq_right h, zero_add,
        wrf_sum_F φ L]
      abel

/-- `S(L) = S(F) + 2 · moment − X_φ ⟨w + ∑F⟩`. -/
private theorem wrf_formula (φ : ℝ) : ∀ (L : List (ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyShoelace w (wulffWalkEdges L) =
      wulffPolyShoelace w (wulffWalkEdges (wrfF φ L)) + 2 * wrfMom φ w L -
        wulffWalkLength L φ * wulffPolyCross (w + wulffWalkSum (wrfF φ L)) (wulffPolyDir φ)
  | [], w => by simp [wrfF, wrfMom_nil, wulffWalkLength, wulffWalkEdges, wulffPolyShoelace]
  | e :: L, w => by
    have ih := wrf_formula φ L (w + wulffWalkVec e)
    by_cases h : wulffPolyDir e.1 = wulffPolyDir φ
    · rw [wrfF_cons_pos φ e L h, wrfMom_cons, ite_eq_left h, wrf_len_cons, ite_eq_left h, wrf_edges_cons,
        wulffPolyShoelace, ih, wrb_sh_shift, wrfMom_shift]
      have hv : wulffWalkVec e = e.2 • wulffPolyDir φ := by simp [wulffWalkVec, h]
      have hs : (wulffWalkEdges (wrfF φ L)).sum = wulffWalkSum (wrfF φ L) := rfl
      rw [hs, hv]
      simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    · rw [wrfF_cons_neg φ e L h, wrfMom_cons, ite_eq_right h, zero_add, wrf_len_cons, ite_eq_right h,
        zero_add, wrf_edges_cons, wrf_edges_cons, wulffPolyShoelace, wulffPolyShoelace, ih,
        wrf_sum_cons, add_assoc w]
      ring

/-! ### Per-direction reinsertion -/

/-- **Per-direction reinsertion (run-free).** Under the hypotheses of `wulff_walk_area_le`, for every angle `φ`
(`d = (cos φ, sin φ)`, `⟨p⟩ = p × d`) and every vertex `u`:
`2 (X_φ ⟨u⟩ − ∑_{ψₖ ∥ d} ℓₖ ⟨pₖ⟩) ≤ Q(x) − S(L)`, with `pₖ` the start vertex of edge `k` and `X_φ` the
total length of the edges parallel to `d`. No bound on the number of edges is used. -/
theorem wulff_walk_direction_moment_gap (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) (φ : ℝ) :
    ∀ u ∈ wulffWalkVerts v L,
      2 * (wulffWalkLength L φ * wulffPolyCross u (wulffPolyDir φ) -
        ((L.zip (wulffWalkVerts v L)).map fun q =>
          if wulffPolyDir q.1.1 = wulffPolyDir φ then q.1.2 * wulffPolyCross q.2 (wulffPolyDir φ)
          else 0).sum) ≤
        wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) := by
  intro u hu
  change 2 * (wulffWalkLength L φ * wulffPolyCross u (wulffPolyDir φ) - wrfMom φ v L) ≤ _
  have hS := (wulff_walk_area_le v v' T L hA hL hdir hlen hclosed).2
  by_cases hex : ∃ e ∈ L, wulffPolyDir e.1 = wulffPolyDir φ
  swap
  · push Not at hex
    have hF : wrfF φ L = L := List.filter_eq_self.2 (fun e he => by simpa using hex e he)
    have hM : wrfMom φ v L = 0 := by
      have := wrfMom_F φ L v
      rwa [hF] at this
    have hX : wulffWalkLength L φ = 0 := by
      have := wrf_len_F φ φ L
      rw [ite_eq_left rfl, hF] at this
      linarith
    rw [hM, hX]
    linarith
  obtain ⟨e0, he0, hd0⟩ := hex
  obtain ⟨A, B, hAB, rfl⟩ := wrb_mem_verts L v u hu
  set X := wulffWalkLength L φ with hXdef
  set L' : List (ℝ × ℝ) := wrfF φ A ++ (e0.1, X) :: wrfF φ B with hL'def
  have hX0 : 0 ≤ X := wrf_len_nonneg φ L hL
  have hmemL : ∀ e, e ∈ wrfF φ A ∨ e ∈ wrfF φ B → e ∈ L := by
    intro e he
    rw [hAB]
    rcases he with he | he
    · exact List.mem_append_left _ (wrfF_mem φ A e he)
    · exact List.mem_append_right _ (wrfF_mem φ B e he)
  have hmem' : ∀ e ∈ L', e ∈ wrfF φ A ∨ e = (e0.1, X) ∨ e ∈ wrfF φ B := by
    intro e he
    simp only [hL'def, List.mem_append, List.mem_cons] at he
    tauto
  have hL' : ∀ e ∈ L', 0 ≤ e.2 := by
    intro e he
    rcases hmem' e he with h | h | h
    · exact hL e (hmemL e (Or.inl h))
    · rw [h]; exact hX0
    · exact hL e (hmemL e (Or.inr h))
  have hdir' : ∀ e ∈ L', ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    rcases hmem' e he with h | h | h
    · exact hdir e (hmemL e (Or.inl h))
    · rw [h]; exact hdir e0 he0
    · exact hdir e (hmemL e (Or.inr h))
  have hXAB : X = wulffWalkLength A φ + wulffWalkLength B φ := by
    rw [hXdef, hAB, wrf_len_append]
  have hlenL' : ∀ ψ, wulffWalkLength L' ψ = wulffWalkLength L ψ := by
    intro ψ
    rw [hL'def, wrf_len_append, wrf_len_cons, hAB, wrf_len_append, wrf_len_F φ ψ A,
      wrf_len_F φ ψ B, hd0]
    rw [hXAB]
    split_ifs <;> ring
  have hlen' : ∀ t ∈ T, wulffWalkLength L' t.1 = t.2.1 := by
    intro t ht
    rw [hlenL', hlen t ht]
  have hclosed' : wulffWalkSum L' = 0 := by
    have h1 := wrf_sum_F φ A
    have h2 := wrf_sum_F φ B
    have h3 : wulffWalkSum A + wulffWalkSum B = 0 := by rw [← wrb_sum_append, ← hAB, hclosed]
    rw [hL'def, wrb_sum_append, wrf_sum_cons]
    simp only [wulffWalkVec]
    rw [hd0, hXAB]
    ext
    · have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.fst h2
      have e3 := congrArg Prod.fst h3
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e1 e2 e3 ⊢
      linarith
    · have e1 := congrArg Prod.snd h1
      have e2 := congrArg Prod.snd h2
      have e3 := congrArg Prod.snd h3
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at e1 e2 e3 ⊢
      linarith
  have hS' := (wulff_walk_area_le v v' T L' hA hL' hdir' hlen' hclosed').2
  have fL := wrf_formula φ L v
  have fL' := wrf_formula φ L' v
  have hFL : wrfF φ L = wrfF φ A ++ wrfF φ B := by rw [hAB, wrfF_append]
  have hFL' : wrfF φ L' = wrfF φ A ++ wrfF φ B := by
    rw [hL'def, wrfF_append, wrfF_idem, wrfF_cons_pos φ (e0.1, X) _ hd0, wrfF_idem]
  have hML' : wrfMom φ v L' = X * wulffPolyCross (v + wulffWalkSum (wrfF φ A)) (wulffPolyDir φ) := by
    rw [hL'def, wrfMom_append, wrfMom_cons, ite_eq_left hd0, wrfMom_F, wrfMom_F]
    ring
  rw [hFL', hML', hlenL' φ, ← hXdef] at fL'
  rw [hFL] at fL
  have hu : wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir φ) =
      wulffPolyCross (v + wulffWalkSum (wrfF φ A)) (wulffPolyDir φ) := by
    rw [wrf_sum_F φ A]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [hu]
  linarith

/-! ### Hull energy gap with the number of facets -/

private theorem wrf_support_congr (K : Set (ℝ × ℝ)) (a b : ℝ)
    (h : wulffPolyDir a = wulffPolyDir b) : wulffSetSupport K a = wulffSetSupport K b := by
  unfold wulffSetSupport
  rw [h]

private theorem wrf_gap_split (K : Set (ℝ × ℝ)) (T : List (ℝ × ℝ × ℝ)) :
    ∀ (L : List (ℝ × ℝ)) (w : ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ p ∈ wulffWalkVerts w L, ∀ ψ, wulffPolyCross p (wulffPolyDir ψ) ≤ wulffSetSupport K ψ) →
      (L.map fun e => e.2 * wulffSetSupport K e.1).sum - wulffPolyShoelace w (wulffWalkEdges L) ≤
        (T.map fun t => wulffWalkLength L t.1 * wulffSetSupport K t.1 - wrfMom t.1 w L).sum
  | [], w, _, _, _ => by
    simp [wulffPolyShoelace, wulffWalkEdges, wulffWalkLength, wrfMom_nil]
  | e :: L, w, hL, hd, hK => by
    have ih := wrf_gap_split K T L (w + wulffWalkVec e)
      (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (fun p hp ψ => hK p (by simp only [wulffWalkVerts, List.mem_cons]; exact Or.inr hp) ψ)
    have hrhs : (T.map fun t => wulffWalkLength (e :: L) t.1 * wulffSetSupport K t.1 -
          wrfMom t.1 w (e :: L)).sum =
        (T.map fun t => if wulffPolyDir e.1 = wulffPolyDir t.1 then
            e.2 * (wulffSetSupport K t.1 - wulffPolyCross w (wulffPolyDir t.1)) else 0).sum +
          (T.map fun t => wulffWalkLength L t.1 * wulffSetSupport K t.1 -
            wrfMom t.1 (w + wulffWalkVec e) L).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [wrf_len_cons, wrfMom_cons]
      split_ifs <;> ring
    have he0 : 0 ≤ e.2 := hL e List.mem_cons_self
    have hwK := hK w (wrf_head w _)
    have hsum : e.2 * (wulffSetSupport K e.1 - wulffPolyCross w (wulffPolyDir e.1)) ≤
        (T.map fun t => if wulffPolyDir e.1 = wulffPolyDir t.1 then
            e.2 * (wulffSetSupport K t.1 - wulffPolyCross w (wulffPolyDir t.1)) else 0).sum := by
      obtain ⟨t, ht, hdt⟩ := hd e List.mem_cons_self
      have hnn : ∀ x ∈ T.map (fun t => if wulffPolyDir e.1 = wulffPolyDir t.1 then
            e.2 * (wulffSetSupport K t.1 - wulffPolyCross w (wulffPolyDir t.1)) else 0), 0 ≤ x := by
        intro x hx
        obtain ⟨t', _, rfl⟩ := List.mem_map.1 hx
        split_ifs
        · exact mul_nonneg he0 (by linarith [hwK t'.1])
        · exact le_refl _
      have := List.single_le_sum hnn _ (List.mem_map.2 ⟨t, ht, rfl⟩)
      rw [ite_eq_left hdt, ← wrf_support_congr K _ _ hdt, ← hdt] at this
      exact this
    rw [hrhs]
    rw [List.map_cons, List.sum_cons, wrf_edges_cons, wulffPolyShoelace]
    have hc : wulffPolyCross w (w + wulffWalkVec e) = e.2 * wulffPolyCross w (wulffPolyDir e.1) := by
      simp only [wulffWalkVec, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [hc]
    linarith

/-- **Energy against the own vertex hull, run-free.** Under the hypotheses of `wulff_walk_area_le`, with `K` the
convex hull of the vertices: `S(L) ≤ E_K(L) ≤ S(L) + |T| (Q(x) − S(L)) / 2`, `|T|` the number of
facet entries (independent of the number of edges of `L`). -/
theorem wulff_walk_hull_energy_gap_facets (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) ≤
        wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
      wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ≤
        wulffPolyShoelace v (wulffWalkEdges L) + T.length *
          (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 := by
  refine ⟨(wulff_walk_hull_energy_gap v v' T L hA hL hdir hlen hclosed).1, ?_⟩
  have hKc : IsCompact (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) :=
    (List.finite_toSet (wulffWalkVerts v L)).isCompact_convexHull ℝ
  set K := convexHull ℝ {u | u ∈ wulffWalkVerts v L} with hKdef
  set δ := wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)
    with hδdef
  have hbdd : ∀ ψ : ℝ, BddAbove ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' K) := by
    intro ψ
    refine (hKc.image ?_).bddAbove
    show Continuous fun p : ℝ × ℝ => p.1 * (wulffPolyDir ψ).2 - p.2 * (wulffPolyDir ψ).1
    exact (continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)
  have hvK : v ∈ K := subset_convexHull ℝ _ (show v ∈ wulffWalkVerts v L from wrf_head v L)
  have hK : ∀ p ∈ wulffWalkVerts v L, ∀ ψ,
      wulffPolyCross p (wulffPolyDir ψ) ≤ wulffSetSupport K ψ :=
    fun p hp ψ => le_csSup (hbdd ψ) ⟨p, subset_convexHull ℝ _ hp, rfl⟩
  have hsplit := wrf_gap_split K T L v hL hdir hK
  have hper : ∀ t ∈ T,
      wulffWalkLength L t.1 * wulffSetSupport K t.1 - wrfMom t.1 v L ≤ δ / 2 := by
    intro t _
    set d := wulffPolyDir t.1
    obtain ⟨u, hu, hmax⟩ : ∃ u ∈ wulffWalkVerts v L, ∀ p ∈ wulffWalkVerts v L,
        wulffPolyCross p d ≤ wulffPolyCross u d := by
      obtain ⟨u, hu, hm⟩ := (wulffWalkVerts v L).toFinset.exists_max_image
        (fun p => wulffPolyCross p d) ⟨v, by simpa using wrf_head v L⟩
      exact ⟨u, by simpa using hu, fun p hp => hm p (by simpa using hp)⟩
    have hhK : wulffSetSupport K t.1 ≤ wulffPolyCross u d := by
      unfold wulffSetSupport
      refine csSup_le ⟨_, ⟨v, hvK, rfl⟩⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact convexHull_min (fun p hp => hmax p hp) (wrb_halfplane_convex _ _) hq
    have h51 := wulff_walk_direction_moment_gap v v' T L hA hL hdir hlen hclosed t.1 u hu
    change 2 * (wulffWalkLength L t.1 * wulffPolyCross u d - wrfMom t.1 v L) ≤ δ at h51
    have hX0 : 0 ≤ wulffWalkLength L t.1 := wrf_len_nonneg t.1 L hL
    have := mul_le_mul_of_nonneg_left hhK hX0
    linarith
  have hcard := List.sum_le_length_nsmul
    (T.map fun t => wulffWalkLength L t.1 * wulffSetSupport K t.1 - wrfMom t.1 v L) (δ / 2)
    (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hper t ht)
  rw [List.length_map, nsmul_eq_mul] at hcard
  unfold wulffWalkSetEnergy
  linarith

/-! ### Vertices lie near a supporting line of the vertex set -/

private theorem wrf_first_far (c : ℝ × ℝ) (η : ℝ) : ∀ (M : List (ℝ × ℝ)) (w : ℝ × ℝ),
    ‖w - c‖ ≤ η →
      (∀ x ∈ wulffWalkVerts w M, ‖x - c‖ ≤ η) ∨
        ∃ P e R, M = P ++ e :: R ∧ (∀ x ∈ wulffWalkVerts w P, ‖x - c‖ ≤ η) ∧
          η < ‖w + wulffWalkSum P + wulffWalkVec e - c‖
  | [], w, hw => by
    left
    intro x hx
    simp only [wulffWalkVerts, List.mem_singleton] at hx
    rw [hx]
    exact hw
  | e :: M, w, hw => by
    by_cases hfar : η < ‖w + wulffWalkVec e - c‖
    · right
      refine ⟨[], e, M, rfl, ?_, by rwa [wrf_sum_nil, add_zero]⟩
      intro x hx
      simp only [wulffWalkVerts, List.mem_singleton] at hx
      rw [hx]
      exact hw
    · rcases wrf_first_far c η M (w + wulffWalkVec e) (not_lt.1 hfar) with hall | ⟨P, e', R, hM, hnear, hf⟩
      · left
        intro x hx
        simp only [wulffWalkVerts, List.mem_cons] at hx
        rcases hx with hx | hx
        · rw [hx]; exact hw
        · exact hall x hx
      · right
        refine ⟨e :: P, e', R, by rw [hM]; rfl, ?_, ?_⟩
        · intro x hx
          simp only [wulffWalkVerts, List.mem_cons] at hx
          rcases hx with hx | hx
          · rw [hx]; exact hw
          · exact hnear x hx
        · rwa [wrf_sum_cons, ← add_assoc w]

/-- **Every vertex lies near a supporting line of the vertex set (run-free).** Under the hypotheses
of `wulff_walk_area_le`, for `η > 0` and every vertex `u`: either every vertex is within `η` of `u`, or there is
`b` with `‖b‖ > η` such that every vertex `w` satisfies `(w − u) × b ≤ (Q(x) − S(L))/2 + 2η‖b‖`
(sup norm). -/
theorem wulff_walk_runfree_vertex_slack (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ u ∈ wulffWalkVerts v L, (∀ w ∈ wulffWalkVerts v L, ‖w - u‖ ≤ η) ∨
      ∃ b : ℝ × ℝ, η < ‖b‖ ∧ ∀ w ∈ wulffWalkVerts v L,
        wulffPolyCross (w - u) b ≤
          (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 +
            2 * η * ‖b‖ := by
  intro u hu
  have hδ : 0 ≤ wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) := by
    have := (wulff_walk_area_le v v' T L hA hL hdir hlen hclosed).2
    linarith
  obtain ⟨A, B, hAB, rfl⟩ := wrb_mem_verts L v u hu
  subst hAB
  -- the rotated walk `B ++ A`, started at `u = v + ∑A`
  have hp : (B ++ A).Perm (A ++ B) := List.perm_append_comm
  have hL' : ∀ e ∈ B ++ A, 0 ≤ e.2 := fun e he => hL e (hp.subset he)
  have hdir' : ∀ e ∈ B ++ A, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1 :=
    fun e he => hdir e (hp.subset he)
  have hlen' : ∀ t ∈ T, wulffWalkLength (B ++ A) t.1 = t.2.1 := by
    intro t ht
    rw [← hlen t ht]
    unfold wulffWalkLength
    exact (hp.map _).sum_eq
  have hclosed' : wulffWalkSum (B ++ A) = 0 := by
    rw [wrb_sum_append, add_comm, ← wrb_sum_append, hclosed]
  set u := v + wulffWalkSum A with hudef
  have huB : u + wulffWalkSum B = v := by
    rw [hudef, add_assoc, ← wrb_sum_append, hclosed, add_zero]
  have hrot : wulffPolyShoelace u (wulffWalkEdges (B ++ A)) =
      wulffPolyShoelace v (wulffWalkEdges (A ++ B)) := by
    simp only [wulffWalkEdges, List.map_append]
    rw [wrf_sh_append, wrf_sh_append]
    have h1 : u + (B.map wulffWalkVec).sum = v := huB
    have h2 : v + (A.map wulffWalkVec).sum = u := rfl
    rw [h1, h2]
    ring
  have hsub : ∀ x ∈ wulffWalkVerts v (A ++ B), x ∈ wulffWalkVerts u (B ++ A) := by
    intro x hx
    rcases wrf_verts_app_sub A B v x hx with h | h
    · apply wrf_verts_right B A u
      rwa [huB]
    · exact wrf_verts_left B A u x h
  rcases wrf_first_far u η (B ++ A) u (by rw [sub_self, norm_zero]; exact hη.le) with
    hall | ⟨P, e, R, hM, hnear, hfar⟩
  · left
    intro w hw
    exact hall w (hsub w hw)
  right
  set b := wulffWalkSum P + wulffWalkVec e with hbdef
  have hfar' : η < ‖b‖ := by
    rwa [show u + wulffWalkSum P + wulffWalkVec e - u = b by rw [hbdef]; abel] at hfar
  refine ⟨b, hfar', ?_⟩
  have hb0 : 0 ≤ 2 * η * ‖b‖ := by positivity
  intro x hx
  have hx' := hsub x hx
  rw [hM] at hx'
  have hnearb : ∀ y ∈ wulffWalkVerts u P, wulffPolyCross (y - u) b ≤ 2 * η * ‖b‖ := by
    intro y hy
    have h1 := wrf_cross_le (y - u) b
    have h2 := mul_le_mul_of_nonneg_right (hnear y hy) (norm_nonneg b)
    nlinarith
  rcases wrf_verts_app_sub P (e :: R) u x hx' with hxP | hxR
  · linarith [hnearb x hxP]
  simp only [wulffWalkVerts, List.mem_cons] at hxR
  rcases hxR with hxe | hxR
  · have hlast : u + wulffWalkSum P ∈ wulffWalkVerts u P := by
      have := wrf_verts_right P [] u _ (wrf_head (u + wulffWalkSum P) [])
      rwa [List.append_nil] at this
    rw [hxe]
    linarith [hnearb _ hlast]
  obtain ⟨R1, R2, hR, hxdef⟩ := wrb_mem_verts R _ x hxR
  have hblk := wulff_walk_block_deficit u v' T (B ++ A) hA hL' hdir' hlen' hclosed' []
    (P ++ [e]) R1 R2 (by rw [hM, hR]; simp)
  rw [hrot] at hblk
  have hPe : wulffWalkSum (P ++ [e]) = b := by
    rw [wrb_sum_append, wrf_sum_cons, wrf_sum_nil, add_zero]
  rw [hPe] at hblk
  have hxu : x - u = b + wulffWalkSum R1 := by
    rw [hxdef, hbdef]
    abel
  have hcr : wulffPolyCross (x - u) b = -wulffPolyCross b (wulffWalkSum R1) := by
    rw [hxu]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring
  rw [hcr]
  linarith

/-! ### Merging a run -/

/-- **Merging a run.** Replacing two consecutive edges `(ψ, a)`, `(ψ', b)` of one direction
(`d(ψ') = d(ψ)`, `a, b ≥ 0`) by `(ψ, a + b)` keeps the shoelace sum, the edge sum, every
per-direction length and the convex hull of the vertices. -/
theorem wulff_walk_merge_run (v : ℝ × ℝ) (A C : List (ℝ × ℝ)) (ψ ψ' a b : ℝ)
    (hd : wulffPolyDir ψ' = wulffPolyDir ψ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    wulffPolyShoelace v (wulffWalkEdges (A ++ (ψ, a + b) :: C)) =
        wulffPolyShoelace v (wulffWalkEdges (A ++ (ψ, a) :: (ψ', b) :: C)) ∧
      wulffWalkSum (A ++ (ψ, a + b) :: C) = wulffWalkSum (A ++ (ψ, a) :: (ψ', b) :: C) ∧
      (∀ φ, wulffWalkLength (A ++ (ψ, a + b) :: C) φ =
        wulffWalkLength (A ++ (ψ, a) :: (ψ', b) :: C) φ) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C)} =
        convexHull ℝ {u | u ∈ wulffWalkVerts v (A ++ (ψ, a) :: (ψ', b) :: C)} := by
  have hvec : wulffWalkVec (ψ, a) + wulffWalkVec (ψ', b) = wulffWalkVec (ψ, a + b) := by
    simp only [wulffWalkVec, hd, add_smul]
  set p := v + wulffWalkSum A with hpdef
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [wulffWalkEdges, List.map_append, List.map_cons]
    rw [wrf_sh_append, wrf_sh_append]
    congr 1
    have hp : v + (A.map wulffWalkVec).sum = p := rfl
    rw [hp, wulffPolyShoelace, wulffPolyShoelace, wulffPolyShoelace, ← hvec, add_assoc p]
    simp only [wulffWalkVec, hd, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  · rw [wrb_sum_append, wrb_sum_append, wrf_sum_cons, wrf_sum_cons, wrf_sum_cons, ← hvec,
      add_assoc]
  · intro φ
    rw [wrf_len_append, wrf_len_append, wrf_len_cons, wrf_len_cons, wrf_len_cons]
    simp only [hd]
    split_ifs <;> ring
  · -- vertex sets: the merged list omits only `p + a d`, which lies on the merged edge
    have hm : ∀ x ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C),
        x ∈ wulffWalkVerts v (A ++ (ψ, a) :: (ψ', b) :: C) := by
      intro x hx
      rcases wrf_verts_app_sub A _ v x hx with h | h
      · exact wrf_verts_left _ _ v x h
      · apply wrf_verts_right
        simp only [wulffWalkVerts, List.mem_cons] at h ⊢
        rw [← hpdef] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · right; right
          rwa [add_assoc, hvec]
    have ho : ∀ x ∈ wulffWalkVerts v (A ++ (ψ, a) :: (ψ', b) :: C),
        x ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C)} := by
      intro x hx
      have hin : ∀ y ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C),
          y ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C)} :=
        fun y hy => subset_convexHull ℝ _ hy
      have hpm : p ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C) :=
        wrf_verts_right _ _ v p (wrf_head _ _)
      have hqm : p + wulffWalkVec (ψ, a + b) ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C) := by
        apply wrf_verts_right
        simp only [wulffWalkVerts, List.mem_cons]
        right
        exact wrf_head _ _
      rcases wrf_verts_app_sub A _ v x hx with h | h
      · exact hin x (wrf_verts_left _ _ v x h)
      simp only [wulffWalkVerts, List.mem_cons] at h
      rw [← hpdef] at h
      rcases h with h | h | h
      · rw [h]; exact hin p hpm
      · -- `x = p + a d` is on the segment from `p` to `p + (a + b) d`
        rw [h]
        refine segment_subset_convexHull hpm hqm ?_
        rcases (add_nonneg ha hb).lt_or_eq with hs | hs
        · refine ⟨b / (a + b), a / (a + b), div_nonneg hb hs.le, div_nonneg ha hs.le, ?_, ?_⟩
          · rw [← add_div, add_comm b a, div_self hs.ne']
          · simp only [wulffWalkVec]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp <;> ring
        · have ha0 : a = 0 := by linarith
          have : wulffWalkVec (ψ, a) = 0 := by simp [wulffWalkVec, ha0]
          rw [this, add_zero]
          exact left_mem_segment ℝ _ _
      · apply hin
        apply wrf_verts_right
        simp only [wulffWalkVerts, List.mem_cons]
        right
        rwa [add_assoc, hvec] at h
    apply le_antisymm
    · exact convexHull_mono (fun x hx => hm x hx)
    · exact convexHull_min (fun x hx => ho x hx) (convex_convexHull ℝ _)

end Coelestis.Surface
