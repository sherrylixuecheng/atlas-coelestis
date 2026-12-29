import Coelestis.Surface.WulffPolygonVolume

/-!
# SF-09 · Equality case of the Lebesgue-area Wulff inequality for a general Wulff shape

**Theory.** Planar Wulff inequality with a general Wulff shape `W` and polygonal competitors, as in
`Surface.WulffPolygonVolume` (SF-09.12): for bounded `W` with `0 ∈ interior W` and a closed walk
`L = [(ψₖ, ℓₖ)]`, `ℓₖ ≥ 0`, `(2A(L)) · (2|W|) ≤ E_W(L)²`, where `2A(L)` is the shoelace sum,
`|W|` the Lebesgue measure and `E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` with `h_W` the support function of `W`.
This module proves the equality case.

**Result.** `wulff_body_volume_energy_eq`: if `W` is compact with `0 ∈ interior W`, `A(L) > 0` and
equality holds, then `W` is a convex polygon: `W` is the convex hull of the vertices of an
admissible convex closed polygon (directions `φᵢ`, edge lengths `yᵢ ≥ 0`) whose facet directions
contain every edge direction of `L`; `|W|` is half its shoelace sum; and the total length of `L` in
each direction `φᵢ` is `k · yᵢ` for one `k > 0`. So the convex rearrangement of `L` (its edges sorted
by angle) is a translate of `k · W`.

**Assumptions.** `W` compact (closedness is what is used; convexity is not assumed, it follows),
`0 ∈ interior W`; `L` closed with `ℓₖ ≥ 0` and positive shoelace sum.

**Not covered.** That the convex hull of `L` itself is `c + k · W` (for a non-convex walk this needs
the equality case of the rearrangement inequality `wulff_walk_area_le`, not proved); curved competitors; the
converse direction; dimension three.

**Proof sketch.** Circumscribe the polygon `W'` of `wulff_body_circumscribed`, with facet directions containing those
of `L` and `h_{W'} = h_W` there, so `E_W(L) = B(x, y)`, the mixed form of the per-direction lengths
`x` of `L` and the edge lengths `y` of `W'`. Then
`E² = S · 2|W| ≤ S · 2|W'| ≤ S · Q(y) ≤ Q(x) Q(y) ≤ B² = E²` (`wulff_polygon_volume_le`, rearrangement `wulff_walk_area_le`,
Minkowski SF-09.1). Equality throughout gives `|W| = |W'|` and `Q(x)Q(y) = B²`, so `x = k y` by
SF-09.6, with `k > 0` because `Q(x) ≥ S > 0`. Finally `W ⊆ W'`, `W' \ W` is null, `W'` is convex
with nonempty interior and `W` is closed, so `W' ⊆ W`.

The admissible-angle construction and the support-function bounds are copies (prefix `we9_`) of
the private helpers `wb_*` of `Surface.WulffConvexBody`; the null-difference lemma is a copy of
`subset_of_null_sdiff` from the SF-13 round-4 draft `Surface.WulffBoxConvexEquality`.

Proof author: Claude Opus 5.5 medium. Catalogue: SF-09 (numbering proposed after SF-09.12).
-/

set_option autoImplicit false

open Real MeasureTheory

namespace Coelestis.Surface

/-! ### An admissible angle list containing given directions -/

private theorem we9_gaps : ∀ l : List ℝ, l.Pairwise (· < ·) →
    (∀ a ∈ l, ∀ b ∈ l, a < b → ∃ c ∈ l, a < c ∧ c - a < π) → WulffPolyGaps l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, hP, hD => by
    have hab : a < b := List.rel_of_pairwise_cons hP (by simp)
    have hP' : (b :: l).Pairwise (· < ·) := hP.of_cons
    have hge : ∀ x ∈ b :: l, b ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons hP' hx).le
    refine ⟨⟨hab, ?_⟩, we9_gaps (b :: l) hP' ?_⟩
    · obtain ⟨c, hc, hac, hca⟩ := hD a (by simp) b (by simp) hab
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hac (lt_irrefl _)
      · have := hge c hc
        linarith
    · intro x hx y hy hxy
      obtain ⟨c, hc, hxc, hcx⟩ :=
        hD x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
      refine ⟨c, ?_, hxc, hcx⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · have := hge x hx
        linarith
      · exact hc

private theorem we9_last_mem : ∀ (a : ℝ) (l : List ℝ), wulffPolyLast a l ∈ a :: l
  | a, [] => by simp [wulffPolyLast]
  | _, b :: l => List.mem_cons_of_mem _ (we9_last_mem b l)

private theorem we9_le_last : ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) →
    ∀ x ∈ a :: l, x ≤ wulffPolyLast a l
  | a, [], _, x, hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact le_rfl
  | a, b :: l, hP, x, hx => by
    have ih := we9_le_last b l hP.of_cons
    show x ≤ wulffPolyLast b l
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (List.rel_of_pairwise_cons hP (by simp)).le (ih b (by simp))
    · exact ih x hx

private theorem we9_dir_mod (ψ : ℝ) :
    wulffPolyDir (toIcoMod two_pi_pos 0 ψ) = wulffPolyDir ψ := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ψ = toIcoMod two_pi_pos 0 ψ + n * (2 * π) :=
    ⟨toIcoDiv two_pi_pos 0 ψ, by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  conv_rhs => rw [hn]
  simp only [wulffPolyDir, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Every finite set of edge directions is contained in an admissible angle list. -/
private theorem we9_angles (L : List (ℝ × ℝ)) : ∃ A : List ℝ, WulffPolyAngles A ∧
    ∀ e ∈ L, ∃ φ ∈ A, wulffPolyDir e.1 = wulffPolyDir φ := by
  classical
  let Q : Finset ℝ := {0, π / 2, π, 3 * π / 2}
  let S : Finset ℝ := (L.map fun e => toIcoMod two_pi_pos 0 e.1).toFinset ∪ Q
  have hS : ∀ x ∈ S, 0 ≤ x ∧ x < 2 * π := by
    intro x hx
    simp only [S, Q, Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with ⟨e, -, rfl⟩ | rfl | rfl | rfl | rfl
    · have := toIcoMod_mem_Ico two_pi_pos 0 e.1
      rw [Set.mem_Ico, zero_add] at this
      exact this
    all_goals constructor <;> linarith [pi_pos]
  have hQ : ∀ q ∈ Q, q ∈ S := fun q hq => Finset.mem_union_right _ hq
  have hmem : ∀ x, x ∈ Finset.sort S ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hP : (Finset.sort S).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  refine ⟨Finset.sort S, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Finset.sort S := (hmem 0).2 (hQ 0 (by simp [Q]))
    obtain ⟨a, l, hal⟩ : ∃ a l, Finset.sort S (fun a b => a ≤ b) = a :: l := by
      cases h : Finset.sort S (fun a b => a ≤ b) with
      | nil => rw [h] at h0; simp at h0
      | cons a l => exact ⟨a, l, rfl⟩
    rw [hal] at hP hmem h0 ⊢
    have ha0 : a = 0 := by
      rcases List.mem_cons.mp h0 with h | h
      · exact h.symm
      · have h1 := List.rel_of_pairwise_cons hP h
        have h2 := (hS a ((hmem a).1 (by simp))).1
        linarith
    have hlast := we9_le_last a l hP (3 * π / 2) ((hmem _).2 (hQ _ (by simp [Q])))
    have hlast' := (hS _ ((hmem _).1 (we9_last_mem a l))).2
    refine ⟨we9_gaps (a :: l) hP ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx' := hS x ((hmem x).1 hx)
      have hy' := hS y ((hmem y).1 hy)
      have hq : ∀ q ∈ Q, x < q → q - x < π → ∃ c ∈ a :: l, x < c ∧ c - x < π :=
        fun q hq h1 h2 => ⟨q, (hmem q).2 (hQ q hq), h1, h2⟩
      by_cases h1 : x < π / 2
      · exact hq (π / 2) (by simp [Q]) h1 (by linarith [pi_pos])
      by_cases h2 : x < π
      · exact hq π (by simp [Q]) h2 (by linarith [pi_pos])
      by_cases h3 : x < 3 * π / 2
      · exact hq (3 * π / 2) (by simp [Q]) h3 (by linarith [pi_pos])
      · exact ⟨y, hy, hxy, by linarith⟩
    · linarith [pi_pos]
    · linarith
  · intro e he
    refine ⟨toIcoMod two_pi_pos 0 e.1, (hmem _).2 ?_, (we9_dir_mod e.1).symm⟩
    exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem he))

/-! ### The support function of a bounded set with `0` in its interior -/

private theorem we9_bdd (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (ψ : ℝ) :
    BddAbove ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' W) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hW
  refine ⟨2 * R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h := hR p hp
  have h1 : |p.1| ≤ R := le_trans (by simpa using norm_fst_le p) h
  have h2 : |p.2| ≤ R := le_trans (by simpa using norm_snd_le p) h
  have e1 : p.1 * sin ψ ≤ |p.1| := le_trans (le_abs_self _)
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one ψ))
  have e2 : -(p.2 * cos ψ) ≤ |p.2| := le_trans (neg_le_abs _)
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one ψ))
  simp only [wulffPolyCross, wulffPolyDir]
  linarith

private theorem we9_le (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (ψ : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ W) : wulffPolyCross p (wulffPolyDir ψ) ≤ wulffSetSupport W ψ :=
  le_csSup (we9_bdd W hW ψ) ⟨p, hp, rfl⟩

private theorem we9_pos (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (ψ : ℝ) : 0 < wulffSetSupport W ψ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let p : ℝ × ℝ := ((ε / 2) * sin ψ, -((ε / 2) * cos ψ))
  have hp : p ∈ W := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    simp only [p, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (half_pos hε)]
    rw [max_lt_iff]
    constructor
    · nlinarith [abs_sin_le_one ψ, abs_nonneg (sin ψ)]
    · nlinarith [abs_cos_le_one ψ, abs_nonneg (cos ψ)]
  have hv : wulffPolyCross p (wulffPolyDir ψ) = ε / 2 := by
    simp only [p, wulffPolyCross, wulffPolyDir]
    linear_combination (ε / 2) * sin_sq_add_cos_sq ψ
  have := we9_le W hW ψ p hp
  linarith


/-- The circumscribed polygon of `wulff_body_circumscribed`, also recording that every edge
direction of `L` is a facet direction of the polygon. -/
private theorem we9_circumscribed (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (L : List (ℝ × ℝ)) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) ∧
      (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      ∀ e ∈ L, wulffSetSupport (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) e.1 =
        wulffSetSupport W e.1 := by
  obtain ⟨A, hA, hdir⟩ := we9_angles L
  have hGA : (A.map fun φ => (φ, wulffSetSupport W φ)).map Prod.fst = A := by
    rw [List.map_map]; exact List.map_id' A
  have hGpos : ∀ g ∈ A.map (fun φ => (φ, wulffSetSupport W φ)), 0 < g.2 := by
    intro g hg
    obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hg
    exact we9_pos W hW h0 φ
  obtain ⟨w, K, hKG, hy, hY, hpos, hset, hgr⟩ :=
    wulff_tension_convexHull _ (by rw [hGA]; exact hA) hGpos
  have hKA : K.map Prod.fst = A := by
    rw [← hGA, ← hKG, List.map_map]; rfl
  have hsub : W ⊆ wulffTensionSet (A.map fun φ => (φ, wulffSetSupport W φ)) := by
    intro p hp g hg
    obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hg
    exact we9_le W hW φ p hp
  refine ⟨w, K, by rw [hKA]; exact hA, hy, hY, hpos, by rw [← hset]; exact hsub, ?_, ?_⟩
  · intro e he
    obtain ⟨φ, hφ, hd⟩ := hdir e he
    rw [← hKA] at hφ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hφ
    exact ⟨t, ht, hd⟩
  intro e he
  rw [← hset]
  obtain ⟨φ, hφ, hd⟩ := hdir e he
  have hne : ((fun p => wulffPolyCross p (wulffPolyDir e.1)) '' W).Nonempty :=
    ⟨_, 0, interior_subset h0, rfl⟩
  apply le_antisymm
  · apply csSup_le (hne.mono (Set.image_mono hsub))
    rintro _ ⟨p, hp, rfl⟩
    have h1 : wulffPolyCross p (wulffPolyDir φ) ≤ wulffSetSupport W φ :=
      hp (φ, wulffSetSupport W φ) (List.mem_map_of_mem hφ)
    unfold wulffSetSupport at h1 ⊢
    rw [hd]
    exact h1
  · exact csSup_le_csSup (hgr e.1).bddAbove hne (Set.image_mono hsub)

/-! ### Convexity removes null sets (copy from the SF-13 round-4 draft) -/

/-- If `A` is convex with nonempty interior, `D` is closed and `A \ D` is null for a measure that
charges open sets, then `A ⊆ D`. -/
private lemma we9_subset_of_null_sdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] {A D : Set E}
    (hA : Convex ℝ A) (hint : (interior A).Nonempty) (hD : IsClosed D) (h0 : μ (A \ D) = 0) :
    A ⊆ D := by
  intro x hx
  by_contra hxD
  have hcl : x ∈ closure (interior A) := by
    rw [hA.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hx
  obtain ⟨y, hyD, hyA⟩ := mem_closure_iff.mp hcl Dᶜ hD.isOpen_compl hxD
  have hpos : 0 < μ (Dᶜ ∩ interior A) :=
    (hD.isOpen_compl.inter isOpen_interior).measure_pos μ ⟨y, hyD, hyA⟩
  have hsub : Dᶜ ∩ interior A ⊆ A \ D := fun z hz => ⟨interior_subset hz.2, hz.1⟩
  exact hpos.ne' (measure_mono_null hsub h0)

/-! ### The competitor's lengths in the `x` slot -/

/-- The polygon `K` with the total length of `L` in each facet direction in the `x` slot. -/
private noncomputable def we9Lab (L : List (ℝ × ℝ)) (K : List (ℝ × ℝ × ℝ)) :
    List (ℝ × ℝ × ℝ) :=
  K.map fun k => (k.1, wulffWalkLength L k.1, k.2.2)

private theorem we9_support (L : List (ℝ × ℝ)) :
    ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)), wulffPolySupport w (we9Lab L K) = wulffPolySupport w K
  | _, [] => rfl
  | w, k :: K => by
    show wulffPolyCross w (wulffPolyDir k.1) ::
        wulffPolySupport (w + k.2.2 • wulffPolyDir k.1) (we9Lab L K) =
      wulffPolyCross w (wulffPolyDir k.1) :: wulffPolySupport (w + k.2.2 • wulffPolyDir k.1) K
    rw [we9_support L _ K]

private theorem we9_shoelace_zero : ∀ (v : ℝ × ℝ) (E : List (ℝ × ℝ)), (∀ e ∈ E, e = 0) →
    wulffPolyShoelace v E = 0
  | _, [], _ => rfl
  | v, e :: E, h => by
    have he : e = 0 := h e (by simp)
    simp only [wulffPolyShoelace, he, add_zero]
    rw [we9_shoelace_zero v E fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [wulffPolyCross, mul_comm]

private theorem we9_length_nonneg (L : List (ℝ × ℝ)) (hL : ∀ e ∈ L, 0 ≤ e.2) (φ : ℝ) :
    0 ≤ wulffWalkLength L φ := by
  unfold wulffWalkLength
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  split_ifs
  · exact hL e he
  · exact le_rfl

/-! ### Main theorem -/

/-- **Equality case of the Wulff inequality with Lebesgue area.** Let `W` be compact with `0` in
its interior and `L` a closed polygonal walk with nonnegative lengths and positive shoelace sum.
If `(2A(L)) · (2|W|) = E_W(L)²`, then `W` is the convex hull of the vertices of an admissible convex
closed polygon whose facet directions contain every edge direction of `L`, `|W|` is half its
shoelace sum, and the total length of `L` in each facet direction is `k` times the corresponding
edge length of `W`, for one `k > 0`. -/
theorem wulff_body_volume_energy_eq (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L))
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ), WulffPolyAngles (T.map Prod.fst) ∧
      (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T) / 2 ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      0 < k ∧ ∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2 := by
  obtain ⟨w, K, hA, hy, hY, hpos, hsub, hdir, hsupp⟩ :=
    we9_circumscribed W hWc.isBounded h0 L
  -- the relabelled polygon `T` carrying the lengths of `L`
  have hTA : (we9Lab L K).map Prod.fst = K.map Prod.fst := by
    simp only [we9Lab, List.map_map]; rfl
  have hTY : wulffPolyYSum (we9Lab L K) = wulffPolyYSum K := by
    simp only [wulffPolyYSum, we9Lab, List.map_map]; rfl
  have hTE : wulffPolyEdgesY (we9Lab L K) = wulffPolyEdgesY K := by
    simp only [wulffPolyEdgesY, we9Lab, List.map_map]; rfl
  have hlen : ∀ t ∈ we9Lab L K, wulffWalkLength L t.1 = t.2.1 := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    rfl
  have hdirT : ∀ e ∈ L, ∃ t ∈ we9Lab L K, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨k, hk, hd⟩ := hdir e he
    exact ⟨_, List.mem_map_of_mem hk, hd⟩
  have hA' : WulffPolyAngles ((we9Lab L K).map Prod.fst) := by rw [hTA]; exact hA
  have hYT : wulffPolyYSum (we9Lab L K) = 0 := by rw [hTY]; exact hY
  obtain ⟨hX, hSle⟩ := wulff_walk_area_le v w (we9Lab L K) L hA' hL hdirT hlen hclosed
  rw [wulffPolyShoelace_eq_mixed w _ hX] at hSle
  have hQY : wulffPolyShoelace w (wulffPolyEdgesY K) = wulffPolyMixed (wulffPolyDiagY (we9Lab L K)) := by
    rw [← hTE, edgesY_eq, wulffPolyShoelace_eq_mixed w _ (by rw [xsum_diagY]; exact hYT),
      diagX_diagY]
  -- the energy is the mixed form
  have hEn : wulffWalkSetEnergy W L = wulffPolyMixed (we9Lab L K) := by
    have h1 : wulffWalkSetEnergy W L =
        wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w K}) L := by
      unfold wulffWalkSetEnergy
      congr 1
      exact List.map_congr_left fun e he => by rw [hsupp e he]
    rw [h1, ← wulff_halfplanes_eq_convexHull w K hA hy hY, wulff_walk_set_energy_eq w K hA hy hY,
      wulff_walk_cryst_energy_facet w K hA hy hY L hdir,
      ← wulffPolyEnergy_eq_mixed w _ hX hYT]
    unfold wulffWalkEnergy wulffPolyEnergy
    rw [we9_support]
    simp only [we9Lab, List.map_map]
    rfl
  -- the volume bound
  have hvolH := wulff_polygon_volume_le w K hA hy hY hpos
  have hvolW : volume W ≤ ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY K) / 2) :=
    (measure_mono hsub).trans hvolH
  have hfin : volume W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvolW
  have hVle : (volume W).toReal ≤ wulffPolyShoelace w (wulffPolyEdgesY K) / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hvolW
  -- the chain of inequalities collapses
  have hMk := wulff_polygon_minkowski _ hA' hX hYT (by rw [← hQY]; exact hpos)
  rw [← hQY] at hMk
  rw [hEn] at hEq
  have h1 : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
      wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY K) :=
    mul_le_mul_of_nonneg_left (by linarith) hS.le
  have h2 : wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY K) ≤
      wulffPolyMixed (wulffPolyDiagX (we9Lab L K)) * wulffPolyShoelace w (wulffPolyEdgesY K) :=
    mul_le_mul_of_nonneg_right hSle hpos.le
  have hV : 2 * (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY K) :=
    mul_left_cancel₀ hS.ne' (le_antisymm h1 (by linarith))
  have hQeq : wulffPolyMixed (wulffPolyDiagX (we9Lab L K)) *
      wulffPolyMixed (wulffPolyDiagY (we9Lab L K)) = wulffPolyMixed (we9Lab L K) ^ 2 := by
    rw [← hQY]; linarith
  obtain ⟨lam, hlam⟩ := wulff_polygon_minkowski_eq _ hA' hX hYT (by rw [← hQY]; exact hpos) hQeq
  -- `lam > 0`: otherwise every length of `L` vanishes and so does `Q(x) ≥ S > 0`
  have hlam0 : 0 < lam := by
    by_contra hle
    push Not at hle
    have hx0 : ∀ e ∈ wulffPolyEdgesX (we9Lab L K), e = 0 := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      have hk1 := hlam _ (List.mem_map_of_mem hk)
      have hk2 : 0 ≤ wulffWalkLength L k.1 := we9_length_nonneg L hL k.1
      have hk3 : lam * k.2.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hy k hk)
      have hz : wulffWalkLength L k.1 = 0 := le_antisymm (by simp only at hk1; linarith) hk2
      show wulffWalkLength L k.1 • wulffPolyDir k.1 = 0
      rw [hz, zero_smul]
    have := wulffPolyShoelace_eq_mixed w _ hX
    rw [we9_shoelace_zero w _ hx0] at this
    linarith
  -- `W' \ W` is null, hence `W' ⊆ W`
  have hWmeas : MeasurableSet W := hWc.isClosed.measurableSet
  have hnull : volume (convexHull ℝ {u | u ∈ wulffPolyVerts w K} \ W) = 0 := by
    rw [measure_sdiff hsub hWmeas.nullMeasurableSet hfin]
    apply tsub_eq_zero_of_le
    calc volume (convexHull ℝ {u | u ∈ wulffPolyVerts w K})
        ≤ ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY K) / 2) := hvolH
      _ = volume W := by
        rw [← ENNReal.ofReal_toReal hfin]
        congr 1
        linarith
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hrev := we9_subset_of_null_sdiff volume (convex_convexHull ℝ _)
    ⟨0, interior_mono hsub h0⟩ hWc.isClosed hnull
  refine ⟨w, K, lam, hA, hy, hY, hpos, Set.Subset.antisymm hsub hrev, by linarith, hdir, hlam0, ?_⟩
  intro t ht
  exact hlam _ (List.mem_map_of_mem ht)

end Coelestis.Surface
