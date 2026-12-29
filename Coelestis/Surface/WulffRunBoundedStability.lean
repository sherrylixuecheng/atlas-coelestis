import Coelestis.Surface.WulffRearrangementStability

/-!
# SF-09 · Stability of the rearrangement equality for walks with a bounded number of edges

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffRearrangementStability`: an
admissible facet angle list `Φ`, a closed walk `L` with nonnegative lengths and edges in the facet
directions, per-direction lengths `xᵢ` (entries `T = [(φᵢ, xᵢ, ·)]`), `S(L)` its shoelace sum and
`Q(x)` that of its convex rearrangement `R(L)` (the convex polygon with lengths `xᵢ`), so
`Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). At `Q(x) = S(L) > 0` the vertex hull of `L` is a translate of `R(L)`
(`wulff_walk_eq_hull_translate`). This module proves the stable version for walks with a bounded number of edges.

**Result.** `wulff_walk_runbounded_hull_stable`: fix `Φ`, an edge bound `R`, a length bound `M`, an
area floor `σ > 0` and `ε > 0`. There is `δ > 0` such that every such walk with at most `R` edges,
total length `≤ M`, `S(L) ≥ σ` and `Q(x) − S(L) ≤ δ` has, for some translation `c`, its vertex hull
and `c + R(L)` within Hausdorff distance `ε` (sup norm, two-sided point form). Hence every vertex of
`L` is within `ε` of `c + R(L)`.
`wulff_walk_runbounded_vertex_near_boundary`: under the same hypotheses every vertex `u` of `L` is
within `ε` of `c + R(L)` and `c + R(L)` lies in a half-plane `{q × d(ψ) ≤ u × d(ψ) + ε}`, so `u` is
within `ε` of a supporting line of `c + R(L)` as well (vertices near `∂(c + R(L))`). Its second half
rests on a direct estimate without compactness (helper `wrb_vertex_slack`): for `η > 0` every vertex
lies within `δ/(2η) + 4Nη` of a supporting line of the vertex set, using the nearest edge of length
`≥ η` before or after it and `wulff_walk_near_support_line`.

**Assumptions.** All explicit: the hypotheses of `wulff_walk_area_le`, `L.length ≤ R` (merging consecutive edges
of equal direction changes neither the edge sum, the shoelace sum, the per-direction lengths nor the
vertex hull, so this is the bound on the number of runs for run-merged walks), `∑ ℓₖ ≤ M`, and
`σ ≤ S(L)` with `σ > 0`.

**Not covered.** The degenerate limit `S → 0`: there the hull form fails (the closed walk
`+1, −1, +1, −1` along one line has `S = Q = 0`, hull a unit segment, `R(L)` a segment of length
`2`), and only a boundary form (vertices near `∂(c + R(L))`) can hold; the run-free version (fails
for compactness reasons, spike counterexample of round 18).

**Proof sketch.** Fix a direction word `Ψ` (finitely many for `≤ R` edges over the finite list `Φ`).
Walks with this word are parametrized by `ℓ ∈ [0, M]^n`; the set `K` of closed ones with `S ≥ σ` is
compact, and `S`, `Q`, the per-direction lengths are continuous. At a point of `K` with `Q = S`,
`wulff_walk_eq_hull_translate` gives `hull(L*) = c + R(L*)`; `wulff_poly_hull_lipschitz` (Lipschitz dependence of polygon hulls on lengths,
applied to the walk and to the rearrangement) makes the goodness set a neighbourhood of that point.
On the compact rest of `K` the deficit `Q − S` is positive, hence has a positive minimum. Translate
to general first vertices and take the minimum over the finitely many words.

Catalogue: SF-09 (numbering proposed after `wulff_walk_rearrangement_near_wulff`).

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

open Set Filter Topology

/-! ### Proof-only definitions: walks with a fixed direction word -/

/-- Walk with direction word `Ψ` and lengths `ℓ` (proof-only). -/
noncomputable def wrbWalk {n : ℕ} (Ψ ℓ : Fin n → ℝ) : List (ℝ × ℝ) :=
  List.ofFn fun k => (Ψ k, ℓ k)

/-- Facet entries `(φ, x_φ, 0)` of the walk `wrbWalk Ψ ℓ` on the angle list `Φ` (proof-only). -/
noncomputable def wrbFacets (Φ : List ℝ) {n : ℕ} (Ψ ℓ : Fin n → ℝ) : List (ℝ × ℝ × ℝ) :=
  Φ.map fun φ => (φ, wulffWalkLength (wrbWalk Ψ ℓ) φ, 0)

/-- Two-sided `ε`-closeness of two sets (proof-only). -/
def wrbNear (ε : ℝ) (A B : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ A, ∃ q ∈ B, ‖p - q‖ ≤ ε) ∧ ∀ q ∈ B, ∃ p ∈ A, ‖p - q‖ ≤ ε

/-! ### Vertex lists, translations -/

theorem wrb_sh_shift (w c : ℝ × ℝ) (E : List (ℝ × ℝ)) :
    wulffPolyShoelace (w + c) E = wulffPolyShoelace w E + wulffPolyCross c E.sum := by
  induction E generalizing w with
  | nil => simp [wulffPolyShoelace, wulffPolyCross]
  | cons e E ih =>
    rw [wulffPolyShoelace, wulffPolyShoelace, show w + c + e = (w + e) + c by abel, ih,
      List.sum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring

theorem wrb_walk_poly : ∀ (U : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    wulffWalkVerts v (U.map fun t => (t.1, t.2.2)) = wulffPolyVerts v U
  | [], _ => rfl
  | t :: U, v => by
    simp only [List.map_cons, wulffWalkVerts, wulffPolyVerts, wulffWalkVec]
    rw [wrb_walk_poly U]

theorem wrb_walk_eq_poly (v : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkVerts v L = wulffPolyVerts v (L.map fun e => (e.1, e.2, e.2)) := by
  rw [← wrb_walk_poly]
  congr 1
  induction L with
  | nil => rfl
  | cons e L ih => simp only [List.map_cons, ← ih]

theorem wrb_poly_verts_add : ∀ (U : List (ℝ × ℝ × ℝ)) (a b : ℝ × ℝ),
    wulffPolyVerts (a + b) U = (wulffPolyVerts b U).map (a + ·)
  | [], _, _ => rfl
  | t :: U, a, b => by
    simp only [wulffPolyVerts, List.map_cons]
    rw [show a + b + t.2.2 • wulffPolyDir t.1 = a + (b + t.2.2 • wulffPolyDir t.1) from
      add_assoc _ _ _, wrb_poly_verts_add U]

theorem wrb_hull_poly_vadd (a : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)) :
    convexHull ℝ {u | u ∈ wulffPolyVerts a U} = a +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts 0 U} := by
  have h := wrb_poly_verts_add U a 0
  rw [add_zero] at h
  rw [← convexHull_vadd, h]
  congr 1
  ext u
  simp [Set.mem_vadd_set]

theorem wrb_hull_walk_vadd (v : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    convexHull ℝ {u | u ∈ wulffWalkVerts v L} = v +ᵥ convexHull ℝ {u | u ∈ wulffWalkVerts 0 L} := by
  rw [wrb_walk_eq_poly, wrb_walk_eq_poly 0, wrb_hull_poly_vadd]

theorem wrb_verts_edges : ∀ (L L' : List (ℝ × ℝ)) (v : ℝ × ℝ),
    wulffWalkEdges L = wulffWalkEdges L' → wulffWalkVerts v L = wulffWalkVerts v L'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [wulffWalkEdges] at h
  | _ :: _, [], _, h => by simp [wulffWalkEdges] at h
  | e :: L, e' :: L', v, h => by
    simp only [wulffWalkEdges, List.map_cons, List.cons.injEq] at h
    simp only [wulffWalkVerts]
    rw [h.1, wrb_verts_edges L L' _ h.2]

theorem wrb_near_vadd (ε : ℝ) (v : ℝ × ℝ) (A B : Set (ℝ × ℝ)) (h : wrbNear ε A B) :
    wrbNear ε (v +ᵥ A) (v +ᵥ B) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h.1 a ha
    exact ⟨v +ᵥ b, Set.vadd_mem_vadd_set hb, by simpa [vadd_eq_add] using hab⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := h.2 b hb
    exact ⟨v +ᵥ a, Set.vadd_mem_vadd_set ha, by simpa [vadd_eq_add] using hab⟩

theorem wrb_tri (p c r r1 : ℝ × ℝ) : ‖p - (c + r)‖ ≤ ‖p - (c + r1)‖ + ‖r - r1‖ := by
  have e : p - (c + r) = (p - (c + r1)) + (r1 - r) := by abel
  rw [e, norm_sub_rev r r1]
  exact norm_add_le _ _

/-! ### Hausdorff closeness from `wulff_poly_hull_lipschitz` -/

theorem wrb_walk_close {n : ℕ} (Ψ ℓ ℓ' : Fin n → ℝ) :
    (∀ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ)},
      ∃ q ∈ convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ')}, ‖p - q‖ ≤ ∑ k, |ℓ k - ℓ' k|) ∧
    (∀ q ∈ convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ')},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ)}, ‖p - q‖ ≤ ∑ k, |ℓ k - ℓ' k|) := by
  have h := wulff_poly_hull_lipschitz 1 (List.ofFn fun k => (Ψ k, ℓ k, ℓ' k)) 0 0
  have e1 : wulffPolyVerts 0 (wulffPolyDiagX (List.ofFn fun k => (Ψ k, ℓ k, ℓ' k))) =
      wulffWalkVerts 0 (wrbWalk Ψ ℓ) := by
    rw [← wrb_walk_poly]
    congr 1
    simp only [wulffPolyDiagX, wrbWalk, List.map_ofFn, Function.comp_def]
  have e2 : wulffPolyVerts 0 (List.ofFn fun k => (Ψ k, ℓ k, ℓ' k)) =
      wulffWalkVerts 0 (wrbWalk Ψ ℓ') := by
    rw [← wrb_walk_poly]
    congr 1
    simp only [wrbWalk, List.map_ofFn, Function.comp_def]
  have e3 : ((List.ofFn fun k => (Ψ k, ℓ k, ℓ' k)).map fun t => |t.2.1 - 1 * t.2.2|).sum =
      ∑ k, |ℓ k - ℓ' k| := by
    simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, one_mul]
  rw [e1, e2, e3, smul_zero, sub_zero, norm_zero, zero_add] at h
  simpa only [one_smul] using h

theorem wrb_poly_close (Φ : List ℝ) (f g : ℝ → ℝ) :
    (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (Φ.map fun φ => (φ, f φ, f φ))},
      ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (Φ.map fun φ => (φ, g φ, g φ))},
        ‖p - q‖ ≤ (Φ.map fun φ => |f φ - g φ|).sum) ∧
    (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (Φ.map fun φ => (φ, g φ, g φ))},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (Φ.map fun φ => (φ, f φ, f φ))},
        ‖p - q‖ ≤ (Φ.map fun φ => |f φ - g φ|).sum) := by
  have h := wulff_poly_hull_lipschitz 1 (Φ.map fun φ => (φ, f φ, g φ)) 0 0
  have e1 : wulffPolyDiagX (Φ.map fun φ => (φ, f φ, g φ)) = Φ.map fun φ => (φ, f φ, f φ) := by
    simp only [wulffPolyDiagX, List.map_map, Function.comp_def]
  have e2 : wulffPolyVerts 0 (Φ.map fun φ => (φ, f φ, g φ)) =
      wulffPolyVerts 0 (Φ.map fun φ => (φ, g φ, g φ)) := by
    rw [← wrb_walk_poly, ← wrb_walk_poly]
    congr 1
    simp only [List.map_map, Function.comp_def]
  have e3 : ((Φ.map fun φ => (φ, f φ, g φ)).map fun t => |t.2.1 - 1 * t.2.2|).sum =
      (Φ.map fun φ => |f φ - g φ|).sum := by
    simp only [List.map_map, Function.comp_def, one_mul]
  rw [e1, e2, e3, smul_zero, sub_zero, norm_zero, zero_add] at h
  simpa only [one_smul] using h

/-! ### Continuity in the lengths -/

theorem wrb_sh_cont {X : Type*} [TopologicalSpace X] :
    ∀ (E : List (X → ℝ × ℝ)), (∀ f ∈ E, Continuous f) → ∀ w : X → ℝ × ℝ, Continuous w →
      Continuous fun ξ => wulffPolyShoelace (w ξ) (E.map fun f => f ξ)
  | [], _, _, _ => by
    simp only [List.map_nil, wulffPolyShoelace]
    exact continuous_const
  | f :: E, hE, w, hw => by
    simp only [List.map_cons, wulffPolyShoelace]
    have hf : Continuous f := hE f (by simp)
    have ih := wrb_sh_cont E (fun g hg => hE g (by simp [hg])) (fun ξ => w ξ + f ξ) (hw.add hf)
    have hc : Continuous fun ξ => wulffPolyCross (w ξ) (w ξ + f ξ) := by
      unfold wulffPolyCross
      fun_prop
    exact hc.add ih

theorem wrb_len_eq {n : ℕ} (Ψ ℓ : Fin n → ℝ) (φ : ℝ) :
    wulffWalkLength (wrbWalk Ψ ℓ) φ =
      ∑ k, if wulffPolyDir (Ψ k) = wulffPolyDir φ then ℓ k else 0 := by
  simp only [wulffWalkLength, wrbWalk, List.map_ofFn, Function.comp_def, List.sum_ofFn]

theorem wrb_len_cont {n : ℕ} (Ψ : Fin n → ℝ) (φ : ℝ) :
    Continuous fun ℓ : Fin n → ℝ => wulffWalkLength (wrbWalk Ψ ℓ) φ := by
  simp only [wrb_len_eq]
  refine continuous_finsetSum _ fun k _ => ?_
  by_cases h : wulffPolyDir (Ψ k) = wulffPolyDir φ
  · exact (continuous_apply k).congr fun ℓ => by simp [h]
  · exact (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ)).congr fun ℓ => by simp [h]

theorem wrb_sum_cont {n : ℕ} (Ψ : Fin n → ℝ) :
    Continuous fun ℓ : Fin n → ℝ => wulffWalkSum (wrbWalk Ψ ℓ) := by
  have h : Continuous fun ℓ : Fin n → ℝ => ∑ k, ℓ k • wulffPolyDir (Ψ k) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const
  refine h.congr fun ℓ => ?_
  simp only [wulffWalkSum, wulffWalkEdges, wrbWalk, List.map_ofFn, Function.comp_def,
    wulffWalkVec, List.sum_ofFn]

theorem wrb_S_cont {n : ℕ} (Ψ : Fin n → ℝ) :
    Continuous fun ℓ : Fin n → ℝ => wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓ)) := by
  have h := wrb_sh_cont (List.ofFn fun k (ℓ : Fin n → ℝ) => ℓ k • wulffPolyDir (Ψ k))
    (fun f hf => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
      exact (continuous_apply k).smul continuous_const) (fun _ => 0) continuous_const
  refine h.congr fun ℓ => ?_
  simp only [wulffWalkEdges, wrbWalk, List.map_ofFn, Function.comp_def, wulffWalkVec]

theorem wrb_Q_cont (Φ : List ℝ) {n : ℕ} (Ψ : Fin n → ℝ) :
    Continuous fun ℓ : Fin n → ℝ => wulffPolyShoelace 0 (wulffPolyEdgesX (wrbFacets Φ Ψ ℓ)) := by
  have h := wrb_sh_cont
    (Φ.map fun φ (ℓ : Fin n → ℝ) => wulffWalkLength (wrbWalk Ψ ℓ) φ • wulffPolyDir φ)
    (fun f hf => by
      obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hf
      exact (wrb_len_cont Ψ φ).smul continuous_const) (fun _ => 0) continuous_const
  refine h.congr fun ℓ => ?_
  simp only [wulffPolyEdgesX, wrbFacets, List.map_map, Function.comp_def]

/-! ### Hypotheses of the rearrangement inequality along a word -/

theorem wrb_hyps (Φ : List ℝ) {n : ℕ} (Ψ : Fin n → ℝ) (hΨ : ∀ k, Ψ k ∈ Φ) (ℓ : Fin n → ℝ) :
    (wrbFacets Φ Ψ ℓ).map Prod.fst = Φ ∧
    (∀ e ∈ wrbWalk Ψ ℓ, ∃ t ∈ wrbFacets Φ Ψ ℓ, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
    (∀ t ∈ wrbFacets Φ Ψ ℓ, wulffWalkLength (wrbWalk Ψ ℓ) t.1 = t.2.1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [wrbFacets, List.map_map, Function.comp_def, List.map_id']
  · intro e he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨_, List.mem_map.2 ⟨Ψ k, hΨ k, rfl⟩, rfl⟩
  · intro t ht
    obtain ⟨φ, -, rfl⟩ := List.mem_map.1 ht
    rfl

theorem wrb_nonneg {n : ℕ} (Ψ ℓ : Fin n → ℝ) (hℓ : ∀ k, 0 ≤ ℓ k) :
    ∀ e ∈ wrbWalk Ψ ℓ, 0 ≤ e.2 := by
  intro e he
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
  exact hℓ k

theorem wrb_diag (Φ : List ℝ) {n : ℕ} (Ψ ℓ : Fin n → ℝ) :
    wulffPolyDiagX (wrbFacets Φ Ψ ℓ) =
      Φ.map fun φ => (φ, wulffWalkLength (wrbWalk Ψ ℓ) φ, wulffWalkLength (wrbWalk Ψ ℓ) φ) := by
  simp only [wulffPolyDiagX, wrbFacets, List.map_map, Function.comp_def]

/-! ### The compactness argument for one word -/

theorem wrb_core (Φ : List ℝ) (hA : WulffPolyAngles Φ) {n : ℕ} (Ψ : Fin n → ℝ)
    (hΨ : ∀ k, Ψ k ∈ Φ) (M σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ℓ : Fin n → ℝ, (∀ k, 0 ≤ ℓ k ∧ ℓ k ≤ M) → wulffWalkSum (wrbWalk Ψ ℓ) = 0 →
      σ ≤ wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓ)) →
      wulffPolyShoelace 0 (wulffPolyEdgesX (wrbFacets Φ Ψ ℓ)) -
          wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓ)) ≤ δ →
      ∃ c : ℝ × ℝ, wrbNear ε (convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ)})
        (c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (wulffPolyDiagX (wrbFacets Φ Ψ ℓ))}) := by
  classical
  set S : (Fin n → ℝ) → ℝ := fun ℓ => wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓ))
    with hSdef
  set D : (Fin n → ℝ) → ℝ := fun ℓ =>
    wulffPolyShoelace 0 (wulffPolyEdgesX (wrbFacets Φ Ψ ℓ)) - S ℓ with hDdef
  set K : Set (Fin n → ℝ) := {ℓ | (∀ k, 0 ≤ ℓ k ∧ ℓ k ≤ M) ∧
    wulffWalkSum (wrbWalk Ψ ℓ) = 0 ∧ σ ≤ S ℓ} with hKdef
  set G : Set (Fin n → ℝ) := {ℓ | ∃ c : ℝ × ℝ,
    wrbNear ε (convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ)})
      (c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (wulffPolyDiagX (wrbFacets Φ Ψ ℓ))})}
    with hGdef
  have hSc : Continuous S := wrb_S_cont Ψ
  have hDc : Continuous D := (wrb_Q_cont Φ Ψ).sub hSc
  -- compactness of `K`
  have hKc : IsCompact K := by
    have hbox : IsCompact (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · have e : K = (⋂ k, {ℓ : Fin n → ℝ | 0 ≤ ℓ k ∧ ℓ k ≤ M}) ∩
          ({ℓ | wulffWalkSum (wrbWalk Ψ ℓ) = 0} ∩ {ℓ | σ ≤ S ℓ}) := by
        ext ℓ
        simp only [hKdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [e]
      exact (isClosed_iInter fun k => (isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_le (continuous_apply k) continuous_const)).inter
        ((isClosed_eq (wrb_sum_cont Ψ) continuous_const).inter (isClosed_le continuous_const hSc))
    · intro ℓ hℓ k _
      exact ⟨(hℓ.1 k).1, (hℓ.1 k).2⟩
  -- the deficit is nonnegative on `K`
  have hD0 : ∀ ℓ ∈ K, 0 ≤ D ℓ := by
    intro ℓ hℓ
    obtain ⟨h1, h2, h3⟩ := wrb_hyps Φ Ψ hΨ ℓ
    have := (wulff_walk_area_le 0 0 (wrbFacets Φ Ψ ℓ) (wrbWalk Ψ ℓ) (by rw [h1]; exact hA)
      (wrb_nonneg Ψ ℓ fun k => (hℓ.1 k).1) h2 h3 hℓ.2.1).2
    simp only [hDdef, hSdef]
    linarith
  -- near an equality point every walk is good
  have hG : ∀ ℓs ∈ K, D ℓs = 0 → G ∈ 𝓝 ℓs := by
    intro ℓs hK hD
    obtain ⟨h1, h2, h3⟩ := wrb_hyps Φ Ψ hΨ ℓs
    have hEq : wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓs)) =
        wulffPolyShoelace 0 (wulffPolyEdgesX (wrbFacets Φ Ψ ℓs)) := by
      simp only [hDdef, hSdef] at hD
      linarith
    have hpos : 0 < wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓs)) :=
      lt_of_lt_of_le hσ hK.2.2
    obtain ⟨c, hc⟩ := wulff_walk_eq_hull_translate 0 0 (wrbFacets Φ Ψ ℓs) (wrbWalk Ψ ℓs)
      (by rw [h1]; exact hA) (wrb_nonneg Ψ ℓs fun k => (hK.1 k).1) h2 h3 hK.2.1 hEq hpos
    rw [wrb_diag] at hc
    set f : (Fin n → ℝ) → ℝ → ℝ := fun ℓ φ => wulffWalkLength (wrbWalk Ψ ℓ) φ with hfdef
    have hcW : Continuous fun ℓ : Fin n → ℝ => ∑ k, |ℓ k - ℓs k| :=
      continuous_finsetSum _ fun k _ => ((continuous_apply k).sub continuous_const).abs
    have hcP : Continuous fun ℓ : Fin n → ℝ => (Φ.map fun φ => |f ℓ φ - f ℓs φ|).sum :=
      continuous_list_sum Φ fun φ _ => ((wrb_len_cont Ψ φ).sub continuous_const).abs
    have hev : Tendsto (fun ℓ : Fin n → ℝ =>
        ∑ k, |ℓ k - ℓs k| + (Φ.map fun φ => |f ℓ φ - f ℓs φ|).sum) (𝓝 ℓs) (𝓝 0) := by
      have h0 : (0 : ℝ) = (fun ℓ : Fin n → ℝ =>
          ∑ k, |ℓ k - ℓs k| + (Φ.map fun φ => |f ℓ φ - f ℓs φ|).sum) ℓs := by simp
      rw [h0]
      exact (hcW.add hcP).tendsto ℓs
    filter_upwards [hev (Iio_mem_nhds hε)] with ℓ hℓ
    have hlt : ∑ k, |ℓ k - ℓs k| + (Φ.map fun φ => |f ℓ φ - f ℓs φ|).sum < ε := hℓ
    have hW := wrb_walk_close Ψ ℓ ℓs
    have hP := wrb_poly_close Φ (f ℓ) (f ℓs)
    refine ⟨c, ?_, ?_⟩
    · intro p hp
      obtain ⟨q1, hq1, hpq1⟩ := hW.1 p hp
      rw [hc] at hq1
      obtain ⟨r1, hr1, rfl⟩ := hq1
      obtain ⟨r, hr, hrr⟩ := hP.2 r1 hr1
      refine ⟨c +ᵥ r, by rw [wrb_diag]; exact Set.vadd_mem_vadd_set hr, ?_⟩
      have := wrb_tri p c r r1
      simp only [vadd_eq_add] at hpq1 ⊢
      linarith
    · rintro _ ⟨r, hr, rfl⟩
      rw [wrb_diag] at hr
      obtain ⟨r1, hr1, hrr⟩ := hP.1 r hr
      have hq : c +ᵥ r1 ∈ convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓs)} := by
        rw [hc]
        exact Set.vadd_mem_vadd_set hr1
      obtain ⟨p, hp, hpq⟩ := hW.2 _ hq
      refine ⟨p, hp, ?_⟩
      have := wrb_tri p c r r1
      simp only [vadd_eq_add] at hpq ⊢
      linarith
  -- compactness: the deficit has a positive minimum off the interior of `G`
  have hK'c : IsCompact (K \ interior G) := hKc.diff isOpen_interior
  by_cases hne : (K \ interior G).Nonempty
  · obtain ⟨m, hm, hmin⟩ := hK'c.exists_isMinOn hne hDc.continuousOn
    have hpos : 0 < D m := by
      rcases (hD0 m hm.1).lt_or_eq with h | h
      · exact h
      · exact absurd (mem_interior_iff_mem_nhds.2 (hG m hm.1 h.symm)) hm.2
    refine ⟨D m / 2, by linarith, ?_⟩
    intro ℓ hb hs hσℓ hδ
    have hK : ℓ ∈ K := ⟨hb, hs, hσℓ⟩
    by_contra hng
    have hmem : ℓ ∈ K \ interior G := ⟨hK, fun hi => hng (interior_subset hi)⟩
    have := isMinOn_iff.1 hmin ℓ hmem
    have hδ' : D ℓ ≤ D m / 2 := hδ
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro ℓ hb hs hσℓ _
    have hK : ℓ ∈ K := ⟨hb, hs, hσℓ⟩
    by_contra hng
    exact hne ⟨ℓ, hK, fun hi => hng (interior_subset hi)⟩

/-! ### Finitely many words -/

theorem wrb_finite_min {ι : Type*} [Finite ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i δ δ', δ' ≤ δ → P i δ → P i δ') (h : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  choose d hd hP using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min d
    exact ⟨d i0, hd i0, fun i => hmono i (d i) (d i0) (hi0 i) (hP i)⟩

/-! ### Main theorem -/

/-- **Run-bounded stability of the rearrangement equality (hull form).** Fix an admissible facet
angle list `Φ`, an edge bound `R`, a length bound `M`, an area floor `σ > 0` and `ε > 0`. There is
`δ > 0` such that every closed walk `L` with nonnegative lengths, edges in the facet directions,
per-direction lengths `xᵢ` recorded in `T` (`T.map Prod.fst = Φ`), at most `R` edges, total length
`≤ M`, shoelace sum `S(L) ≥ σ` and `Q(x) − S(L) ≤ δ` has, for some `c`, its vertex hull and
`c + R(L)` (`R(L)` the vertex hull of the convex polygon with lengths `xᵢ` started at `v'`) within
`ε` of each other in both directions (sup norm). -/
theorem wulff_walk_runbounded_hull_stable (Φ : List ℝ) (hA : WulffPolyAngles Φ) (R : ℕ)
    (M σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)),
      T.map Prod.fst = Φ → (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      L.length ≤ R → (L.map Prod.snd).sum ≤ M →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) ≤ δ →
      ∃ c : ℝ × ℝ,
        (∀ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)}, ‖p - q‖ ≤ ε) ∧
        (∀ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
          ∃ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L}, ‖p - q‖ ≤ ε) := by
  classical
  have : Finite {φ // φ ∈ Φ} := (List.finite_toSet Φ).to_subtype
  obtain ⟨δ, hδ, hP⟩ := wrb_finite_min (ι := Σ n : Fin (R + 1), Fin n → {φ // φ ∈ Φ})
    (fun i δ => ∀ ℓ : Fin i.1 → ℝ, (∀ k, 0 ≤ ℓ k ∧ ℓ k ≤ M) →
      wulffWalkSum (wrbWalk (fun k => (i.2 k : ℝ)) ℓ) = 0 →
      σ ≤ wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk (fun k => (i.2 k : ℝ)) ℓ)) →
      wulffPolyShoelace 0 (wulffPolyEdgesX (wrbFacets Φ (fun k => (i.2 k : ℝ)) ℓ)) -
          wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk (fun k => (i.2 k : ℝ)) ℓ)) ≤ δ →
      ∃ c : ℝ × ℝ, wrbNear ε
        (convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk (fun k => (i.2 k : ℝ)) ℓ)})
        (c +ᵥ convexHull ℝ
          {u | u ∈ wulffPolyVerts 0 (wulffPolyDiagX (wrbFacets Φ (fun k => (i.2 k : ℝ)) ℓ))}))
    (fun i δ δ' hle h ℓ h1 h2 h3 h4 => h ℓ h1 h2 h3 (h4.trans hle))
    (fun i => wrb_core Φ hA (fun k => (i.2 k : ℝ)) (fun k => (i.2 k).2) M σ ε hσ hε)
  refine ⟨δ, hδ, ?_⟩
  intro v v' T L hT hL hdir hlen hcl hR hM hσL hδL
  -- the direction word of `L`
  have hrep : ∀ k : Fin L.length, ∃ φ, φ ∈ Φ ∧ wulffPolyDir φ = wulffPolyDir (L.get k).1 := by
    intro k
    obtain ⟨t, ht, hdt⟩ := hdir (L.get k) (List.get_mem L k)
    exact ⟨t.1, hT ▸ List.mem_map_of_mem ht, hdt.symm⟩
  choose Ψ hΨΦ hΨd using hrep
  set ℓ : Fin L.length → ℝ := fun k => (L.get k).2 with hℓdef
  have hLof : L = List.ofFn fun k => L.get k := (List.ofFn_get L).symm
  have hE : wulffWalkEdges (wrbWalk Ψ ℓ) = wulffWalkEdges L := by
    conv_rhs => rw [hLof]
    simp only [wulffWalkEdges, wrbWalk, List.map_ofFn, Function.comp_def, wulffWalkVec, hΨd, hℓdef]
  have hlenw : ∀ φ, wulffWalkLength (wrbWalk Ψ ℓ) φ = wulffWalkLength L φ := by
    intro φ
    conv_rhs => rw [hLof]
    simp only [wulffWalkLength, wrbWalk, List.map_ofFn, Function.comp_def, hΨd, hℓdef]
  have hsumw : wulffWalkSum (wrbWalk Ψ ℓ) = 0 := by
    rw [wulffWalkSum, hE]
    exact hcl
  have hb : ∀ k, 0 ≤ ℓ k ∧ ℓ k ≤ M := by
    intro k
    have hmem : (L.get k).2 ∈ L.map Prod.snd := List.mem_map_of_mem (List.get_mem L k)
    refine ⟨hL _ (List.get_mem L k), le_trans ?_ hM⟩
    refine List.single_le_sum (fun x hx => ?_) _ hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hL e he
  -- shoelace sums do not depend on the first vertex
  have hSv : wulffPolyShoelace v (wulffWalkEdges L) =
      wulffPolyShoelace 0 (wulffWalkEdges (wrbWalk Ψ ℓ)) := by
    have h := wrb_sh_shift 0 v (wulffWalkEdges L)
    rw [zero_add] at h
    rw [h, hE]
    have : (wulffWalkEdges L).sum = 0 := hcl
    rw [this]
    simp [wulffPolyCross]
  obtain ⟨g1, g2, g3⟩ := wrb_hyps Φ Ψ hΨΦ ℓ
  have hXw := (wulff_walk_area_le 0 0 (wrbFacets Φ Ψ ℓ) (wrbWalk Ψ ℓ) (by rw [g1]; exact hA)
    (wrb_nonneg Ψ ℓ fun k => (hb k).1) g2 g3 hsumw).1
  have hXT := (wulff_walk_area_le v v' T L (by rw [hT]; exact hA) hL hdir hlen hcl).1
  have hdiag : wulffPolyDiagX T = wulffPolyDiagX (wrbFacets Φ Ψ ℓ) := by
    rw [wrb_diag, ← hT, List.map_map]
    unfold wulffPolyDiagX
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply, hlenw, hlen t ht]
  have hQv : wulffPolyShoelace v' (wulffPolyEdgesX T) =
      wulffPolyShoelace 0 (wulffPolyEdgesX (wrbFacets Φ Ψ ℓ)) := by
    rw [wulffPolyShoelace_eq_mixed v' T hXT, wulffPolyShoelace_eq_mixed 0 _ hXw, hdiag]
  -- apply the word result
  have hRn : L.length < R + 1 := by omega
  obtain ⟨c0, hc0⟩ := hP ⟨⟨L.length, hRn⟩, fun k => ⟨Ψ k, hΨΦ k⟩⟩ ℓ hb hsumw (by rw [← hSv]; exact hσL)
    (by rw [← hSv, ← hQv]; exact hδL)
  have hverts : wulffWalkVerts v L = wulffWalkVerts v (wrbWalk Ψ ℓ) :=
    wrb_verts_edges L _ v hE.symm
  refine ⟨v + c0 - v', ?_⟩
  have hfin := wrb_near_vadd ε v _ _ hc0
  have e1 : convexHull ℝ {u | u ∈ wulffWalkVerts v L} =
      v +ᵥ convexHull ℝ {u | u ∈ wulffWalkVerts 0 (wrbWalk Ψ ℓ)} := by
    rw [hverts, wrb_hull_walk_vadd]
  have e2 : (v + c0 - v') +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)} =
      v +ᵥ (c0 +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts 0 (wulffPolyDiagX (wrbFacets Φ Ψ ℓ))}) := by
    rw [wrb_hull_poly_vadd v', hdiag, vadd_vadd, vadd_vadd]
    congr 1
    abel
  rw [e1, e2]
  exact hfin

/-! ### Vertices near supporting lines (direct estimate, no compactness) -/

theorem wrb_dir_norm (φ : ℝ) : ‖wulffPolyDir φ‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp only [wulffPolyDir, Real.norm_eq_abs]
  exact max_le (abs_cos_le_one φ) (abs_sin_le_one φ)

theorem wrb_cross_add (a b d : ℝ × ℝ) :
    wulffPolyCross (a + b) d = wulffPolyCross a d + wulffPolyCross b d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
  ring

theorem wrb_cross_self (s ψ : ℝ) : wulffPolyCross (s • wulffPolyDir ψ) (wulffPolyDir ψ) = 0 := by
  simp only [wulffPolyCross, wulffPolyDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem wrb_cross_le (z : ℝ × ℝ) (ψ : ℝ) : |wulffPolyCross z (wulffPolyDir ψ)| ≤ 2 * ‖z‖ := by
  have h1 : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  have hs : |z.1 * sin ψ| ≤ ‖z‖ := by
    rw [abs_mul]
    nlinarith [abs_nonneg z.1, abs_sin_le_one ψ, abs_nonneg (sin ψ)]
  have hc : |z.2 * cos ψ| ≤ ‖z‖ := by
    rw [abs_mul]
    nlinarith [abs_nonneg z.2, abs_cos_le_one ψ, abs_nonneg (cos ψ)]
  simp only [wulffPolyCross, wulffPolyDir]
  rw [abs_le] at hs hc ⊢
  constructor <;> linarith [hs.1, hs.2, hc.1, hc.2]

theorem wrb_halfplane_convex (d : ℝ × ℝ) (C : ℝ) :
    Convex ℝ {p : ℝ × ℝ | wulffPolyCross p d ≤ C} := by
  intro x hx y hy a b ha hb hab
  change wulffPolyCross x d ≤ C at hx
  change wulffPolyCross y d ≤ C at hy
  change wulffPolyCross (a • x + b • y) d ≤ C
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have e1 := mul_le_mul_of_nonneg_left hx ha
  have e2 := mul_le_mul_of_nonneg_left hy hb
  have e3 : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
  nlinarith

theorem wrb_sum_append (A B : List (ℝ × ℝ)) :
    wulffWalkSum (A ++ B) = wulffWalkSum A + wulffWalkSum B := by
  simp [wulffWalkSum, wulffWalkEdges]

theorem wrb_sum_cons (e : ℝ × ℝ) (A : List (ℝ × ℝ)) :
    wulffWalkSum (e :: A) = e.2 • wulffPolyDir e.1 + wulffWalkSum A := by
  simp [wulffWalkSum, wulffWalkEdges, wulffWalkVec]

theorem wrb_mem_verts : ∀ (L : List (ℝ × ℝ)) (v u : ℝ × ℝ), u ∈ wulffWalkVerts v L →
    ∃ A B, L = A ++ B ∧ u = v + wulffWalkSum A
  | [], v, u, h => by
    simp only [wulffWalkVerts, List.mem_singleton] at h
    exact ⟨[], [], rfl, by simp [h, wulffWalkSum, wulffWalkEdges]⟩
  | e :: L, v, u, h => by
    simp only [wulffWalkVerts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], e :: L, rfl, by simp [wulffWalkSum, wulffWalkEdges]⟩
    · obtain ⟨A, B, rfl, hu⟩ := wrb_mem_verts L _ u h
      refine ⟨e :: A, B, rfl, ?_⟩
      rw [hu, wrb_sum_cons, wulffWalkVec, add_assoc]

theorem wrb_short_sum (η : ℝ) : ∀ B : List (ℝ × ℝ), (∀ e ∈ B, 0 ≤ e.2 ∧ e.2 < η) →
    ‖wulffWalkSum B‖ ≤ B.length * η
  | [], _ => by simp [wulffWalkSum, wulffWalkEdges]
  | e :: B, h => by
    have ih := wrb_short_sum η B fun x hx => h x (by simp [hx])
    have he := h e (by simp)
    have hn : ‖e.2 • wulffPolyDir e.1‖ ≤ e.2 := by
      rw [norm_smul, Real.norm_of_nonneg he.1]
      exact mul_le_of_le_one_right he.1 (wrb_dir_norm e.1)
    rw [wrb_sum_cons, List.length_cons, Nat.cast_succ]
    have := norm_add_le (e.2 • wulffPolyDir e.1) (wulffWalkSum B)
    nlinarith [he.2]

theorem wrb_first_long (η : ℝ) : ∀ B : List (ℝ × ℝ),
    (∀ e ∈ B, e.2 < η) ∨ ∃ B1 e B2, B = B1 ++ e :: B2 ∧ (∀ x ∈ B1, x.2 < η) ∧ η ≤ e.2
  | [] => Or.inl (by simp)
  | b :: B => by
    by_cases hb : η ≤ b.2
    · exact Or.inr ⟨[], b, B, rfl, by simp, hb⟩
    · rcases wrb_first_long η B with h | ⟨B1, e, B2, rfl, h1, h2⟩
      · refine Or.inl fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · exact not_le.1 hb
        · exact h x hx
      · refine Or.inr ⟨b :: B1, e, B2, rfl, fun x hx => ?_, h2⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact not_le.1 hb
        · exact h1 x hx

theorem wrb_last_long (η : ℝ) : ∀ A : List (ℝ × ℝ),
    (∀ e ∈ A, e.2 < η) ∨ ∃ A1 e A2, A = A1 ++ e :: A2 ∧ η ≤ e.2 ∧ (∀ x ∈ A2, x.2 < η)
  | [] => Or.inl (by simp)
  | a :: A => by
    rcases wrb_last_long η A with h | ⟨A1, e, A2, rfl, h1, h2⟩
    · by_cases ha : η ≤ a.2
      · exact Or.inr ⟨[], a, A, rfl, ha, h⟩
      · refine Or.inl fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · exact not_le.1 ha
        · exact h x hx
    · exact Or.inr ⟨a :: A1, e, A2, rfl, h1, h2⟩

/-- **Every vertex is near a supporting line of the vertex set** (no bound on the number of edges
needed for the statement; the slack carries `N = L.length`). Under the hypotheses of `wulff_walk_area_le`, for
`η > 0` every vertex `u` has a direction `ψ` with `w × d(ψ) ≤ u × d(ψ) + δ/(2η) + 4Nη` for all
vertices `w`, `δ = Q(x) − S(L)`. -/
theorem wrb_vertex_slack (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ u ∈ wulffWalkVerts v L, ∃ ψ : ℝ, ∀ w ∈ wulffWalkVerts v L,
      wulffPolyCross w (wulffPolyDir ψ) ≤ wulffPolyCross u (wulffPolyDir ψ) +
        (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) /
          (2 * η) + 4 * (L.length * η) := by
  have hδ0 := (wulff_walk_area_le v v' T L hA hL hdir hlen hclosed).2
  have hδ : 0 ≤ wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) :=
    sub_nonneg.2 hδ0
  generalize hδdef : wulffPolyShoelace v' (wulffPolyEdgesX T) -
    wulffPolyShoelace v (wulffWalkEdges L) = δ at hδ ⊢
  have key : ∀ (P : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)), L = P ++ e :: C → η ≤ e.2 →
      ∀ w ∈ wulffWalkVerts v L, wulffPolyCross w (wulffPolyDir e.1) ≤
        wulffPolyCross (v + wulffWalkSum P) (wulffPolyDir e.1) + δ / (2 * η) := by
    intro P e C hsplit he w hw
    have hs := wulff_walk_near_support_line v v' T L hA hL hdir hlen hclosed P e C hsplit w hw
    rw [hδdef] at hs
    have hX : wulffPolyCross w (wulffPolyDir e.1) -
        wulffPolyCross (v + wulffWalkSum P) (wulffPolyDir e.1) ≤ δ / (2 * η) := by
      rcases le_or_gt (wulffPolyCross w (wulffPolyDir e.1) -
          wulffPolyCross (v + wulffWalkSum P) (wulffPolyDir e.1)) 0 with h | h
      · exact h.trans (div_nonneg hδ (by positivity))
      · rw [le_div_iff₀ (by positivity)]
        nlinarith
    linarith
  have hlenle : ∀ P Q : List (ℝ × ℝ), L = P ++ Q → (P.length : ℝ) ≤ L.length := by
    intro P Q h
    rw [h, List.length_append]
    push_cast
    linarith [(Nat.cast_nonneg Q.length : (0 : ℝ) ≤ Q.length)]
  have l0 : 0 ≤ (L.length : ℝ) * η := by positivity
  intro u hu
  obtain ⟨A, B, hAB, hu⟩ := wrb_mem_verts L v u hu
  rcases wrb_first_long η B with hB | ⟨B1, e, B2, rfl, hB1, he⟩
  · rcases wrb_last_long η A with hA' | ⟨A1, e, A2, rfl, he, hA2⟩
    · -- all edges short: all vertices are close to `u`
      refine ⟨0, fun w hw => ?_⟩
      obtain ⟨A', B', hAB', hw'⟩ := wrb_mem_verts L v w hw
      have hallL : ∀ x ∈ L, x.2 < η := by
        intro x hx
        rw [hAB, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hA' x hx
        · exact hB x hx
      have hnA := wrb_short_sum η A fun x hx =>
        ⟨hL x (by rw [hAB]; simp [hx]), hA' x hx⟩
      have hnA' := wrb_short_sum η A' fun x hx =>
        ⟨hL x (by rw [hAB']; simp [hx]), hallL x (by rw [hAB']; simp [hx])⟩
      have l1 := mul_le_mul_of_nonneg_right (hlenle A B hAB) hη.le
      have l2 := mul_le_mul_of_nonneg_right (hlenle A' B' hAB') hη.le
      have hwu : w = u + (wulffWalkSum A' - wulffWalkSum A) := by rw [hw', hu]; abel
      have hc := (abs_le.1 (wrb_cross_le (wulffWalkSum A' - wulffWalkSum A) 0)).2
      have hn := norm_sub_le (wulffWalkSum A') (wulffWalkSum A)
      rw [hwu, wrb_cross_add]
      have : 0 ≤ δ / (2 * η) := div_nonneg hδ (by positivity)
      linarith
    · -- the last long edge before `u`
      refine ⟨e.1, fun w hw => ?_⟩
      have hsplit : L = A1 ++ e :: (A2 ++ B) := by rw [hAB]; simp
      have h1 := key A1 e (A2 ++ B) hsplit he w hw
      have hu' : u = (v + wulffWalkSum A1) + e.2 • wulffPolyDir e.1 + wulffWalkSum A2 := by
        rw [hu, wrb_sum_append, wrb_sum_cons]
        abel
      have hn := wrb_short_sum η A2 fun x hx =>
        ⟨hL x (by rw [hAB]; simp [hx]), hA2 x hx⟩
      have hlA2 : (A2.length : ℝ) ≤ L.length := by
        have := hlenle (A1 ++ [e] ++ A2) B (by rw [hAB]; simp)
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        push_cast at this
        linarith [(Nat.cast_nonneg A1.length : (0 : ℝ) ≤ A1.length)]
      have l1 := mul_le_mul_of_nonneg_right hlA2 hη.le
      have hc := (abs_le.1 (wrb_cross_le (wulffWalkSum A2) e.1)).1
      rw [hu', wrb_cross_add, wrb_cross_add, wrb_cross_self]
      linarith
  · -- the first long edge after `u`
    refine ⟨e.1, fun w hw => ?_⟩
    have hsplit : L = (A ++ B1) ++ e :: B2 := by rw [hAB, List.append_assoc]
    have h1 := key (A ++ B1) e B2 hsplit he w hw
    have hp : v + wulffWalkSum (A ++ B1) = u + wulffWalkSum B1 := by
      rw [hu, wrb_sum_append, add_assoc]
    rw [hp, wrb_cross_add] at h1
    have hn := wrb_short_sum η B1 fun x hx =>
      ⟨hL x (by rw [hAB]; simp [hx]), hB1 x hx⟩
    have hlB : (B1.length : ℝ) ≤ L.length := by
      have := hlenle (A ++ B1) (e :: B2) hsplit
      simp only [List.length_append] at this
      push_cast at this
      linarith [(Nat.cast_nonneg A.length : (0 : ℝ) ≤ A.length)]
    have l1 := mul_le_mul_of_nonneg_right hlB hη.le
    have hc := (abs_le.1 (wrb_cross_le (wulffWalkSum B1) e.1)).2
    linarith

/-- **Run-bounded stability, vertex form.** Under the hypotheses of
`wulff_walk_runbounded_hull_stable`, every vertex `u` of `L` is within `ε` of `c + R(L)`, and
`c + R(L)` lies in the half-plane `{q | q × d(ψ) ≤ u × d(ψ) + ε}` for some direction `ψ`: `u` is
within `ε` of `c + R(L)` and within `ε` of one of its supporting lines. -/
theorem wulff_walk_runbounded_vertex_near_boundary (Φ : List ℝ) (hA : WulffPolyAngles Φ) (R : ℕ)
    (M σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)),
      T.map Prod.fst = Φ → (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      L.length ≤ R → (L.map Prod.snd).sum ≤ M →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) ≤ δ →
      ∃ c : ℝ × ℝ, ∀ u ∈ wulffWalkVerts v L,
        (∃ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)}, ‖u - q‖ ≤ ε) ∧
        ∃ ψ : ℝ, ∀ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
          wulffPolyCross q (wulffPolyDir ψ) ≤ wulffPolyCross u (wulffPolyDir ψ) + ε := by
  obtain ⟨δ1, hδ1, h1⟩ := wulff_walk_runbounded_hull_stable Φ hA R M σ (ε / 4) hσ (by linarith)
  have hη : 0 < ε / (16 * (R + 1)) := by positivity
  have hηe : ε / (16 * (R + 1)) * (16 * (R + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨min δ1 (ε * (ε / (16 * (R + 1))) / 2), lt_min hδ1 (by positivity), ?_⟩
  intro v v' T L hT hL hdir hlen hcl hR hM hσL hδL
  obtain ⟨c, hc1, hc2⟩ := h1 v v' T L hT hL hdir hlen hcl hR hM hσL (hδL.trans (min_le_left _ _))
  refine ⟨c, fun u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨q, hq, hd⟩ := hc1 u (subset_convexHull ℝ _ hu)
    exact ⟨q, hq, by linarith⟩
  · obtain ⟨ψ, hψ⟩ := wrb_vertex_slack v v' T L (by rw [hT]; exact hA) hL hdir hlen hcl _ hη u hu
    refine ⟨ψ, fun q hq => ?_⟩
    obtain ⟨p, hp, hpq⟩ := hc2 q hq
    have hpl := (convexHull_min (fun w hw => hψ w hw) (wrb_halfplane_convex _ _)) hp
    change wulffPolyCross p (wulffPolyDir ψ) ≤ _ at hpl
    have hcr := (abs_le.1 (wrb_cross_le (q - p) ψ)).2
    have hqp : q = p + (q - p) := by abel
    rw [hqp, wrb_cross_add]
    rw [norm_sub_rev] at hpq
    have hδ2 : wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) ≤
        ε * (ε / (16 * (R + 1))) / 2 := hδL.trans (min_le_right _ _)
    have hdiv : (wulffPolyShoelace v' (wulffPolyEdgesX T) -
        wulffPolyShoelace v (wulffWalkEdges L)) / (2 * (ε / (16 * (R + 1)))) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hRl : (L.length : ℝ) ≤ R := by exact_mod_cast hR
    have hlen4 : 4 * (L.length * (ε / (16 * (R + 1)))) ≤ ε / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hRl hη.le]
    linarith

end Coelestis.Surface
