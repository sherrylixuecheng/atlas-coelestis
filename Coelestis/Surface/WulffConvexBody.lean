import Coelestis.Surface.WulffConvexHull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SF-09 · Wulff inequality for a general Wulff shape against polygonal competitors

**Theory.** Planar Wulff inequality with a general (not necessarily polygonal) Wulff shape. Let
`W ⊆ ℝ²` be bounded with `0` in its interior (a compact convex body containing the origin in its
interior is the intended case; neither compactness nor convexity is used). Its support function is
`h_W(ψ) = sup_{p ∈ W} ⟨p, n(ψ)⟩` at the outward normal `n(ψ) = (sin ψ, −cos ψ)` of an edge in
direction `(cos ψ, sin ψ)` (`wulffSetSupport`). The surface tension is `γ = h_W`. A competitor is a
closed polygonal walk `L = [(ψₖ, ℓₖ)]`, `ℓₖ ≥ 0`, arbitrary edge directions; its energy is
`E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` (`wulffWalkSetEnergy`) and its signed area is half the shoelace sum.

**Area of `W`.** The area used here is the *outer polygonal area* `wulffOuterArea W`: the infimum
of the areas (half shoelace sums) of the convex polygons with admissible edge directions,
nonnegative edge lengths and positive area whose vertex hull contains `W`. It is defined without
any hypothesis on `W`. For a compact convex `W` it equals the Lebesgue measure of `W`; that
identification (Lebesgue measure of a convex polygon equals its shoelace area, plus outer
approximation of a convex body by circumscribed polygons) is **not** proved here, and only the
inequality `volume W ≤ wulffOuterArea W` would be needed to restate the result with `volume`.

**Results.**
* `wulff_body_circumscribed`: for every finite list of edge directions there is a circumscribed
  convex polygon `W' ⊇ W` (admissible directions containing those of `L`, positive area) whose
  support function agrees with `h_W` at every edge normal of `L`.
* `wulff_body_energy_sq`: the Wulff inequality `(2A(L)) · (2 · wulffOuterArea W) ≤ E_W(L)²`,
  i.e. `E_W(L)² ≥ 4 · area(W) · A(L)` with the outer polygonal area of `W`.
* `wulff_body_volume_energy_sq_of_polygon_area` (bridge form, not a replacement): the same
  inequality with the Lebesgue measure of `W`, under the explicit hypothesis `hPoly` that every
  admissible convex polygon has Lebesgue measure at most its shoelace area. `hPoly` is a statement
  about polygons only (it does not mention `W`); it is the one bridge still owed.

**Assumptions.** `W` bounded with `0 ∈ interior W`; walk lengths `ℓₖ ≥ 0`, walk closed. Signed
shoelace area, so non-convex and self-intersecting walks are allowed.

**Not covered.** `volume W = wulffOuterArea W` (see above); curved competitors; equality case for
non-polygonal `W`; dimension three.

**Proof sketch.** Reduce every edge angle of `L` modulo `2π` into `[0, 2π)`, add `0, π/2, π, 3π/2`
and sort: consecutive gaps are `< π`, the span is in `[3π/2, 2π)`, so the list is admissible.
Prescribe the tensions `γᵢ = h_W(φᵢ) > 0` (positive because a small ball around `0` lies in `W`).
`wulff_tension_convexHull` gives a convex polygon `W'` with `{p : ⟨p, nᵢ⟩ ≤ γᵢ} = hull` of its
vertices; `W ⊆ W'` by definition of the supremum, so `h_W ≤ h_{W'}`, and at a facet direction
`h_{W'}(φᵢ) ≤ γᵢ = h_W(φᵢ)`. Hence `E_{W'}(L) = E_W(L)`, and `wulff_halfplane_walk_energy_sq` for
`(L, W')` gives `(2A(L)) (2A(W')) ≤ E_W(L)²`; finally `wulffOuterArea W ≤ A(W')`.

Catalogue: SF-09 (unnumbered `wulff_body_circumscribed`, `wulff_body_energy_sq`; the conditional bridge form is an unnumbered helper).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Outer polygonal area of `S`: the infimum of the areas `(shoelace sum)/2` of convex closed
polygons (admissible edge directions, lengths `≥ 0`, positive area) whose vertex hull contains `S`. -/
noncomputable def wulffOuterArea (S : Set (ℝ × ℝ)) : ℝ :=
  sInf {a | ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) ∧
    (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
    S ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
    a = wulffPolyShoelace w (wulffPolyEdgesY T) / 2}

/-! ### An admissible angle list containing given directions -/

private theorem wb_gaps : ∀ l : List ℝ, l.Pairwise (· < ·) →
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
    refine ⟨⟨hab, ?_⟩, wb_gaps (b :: l) hP' ?_⟩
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

private theorem wb_last_mem : ∀ (a : ℝ) (l : List ℝ), wulffPolyLast a l ∈ a :: l
  | a, [] => by simp [wulffPolyLast]
  | _, b :: l => List.mem_cons_of_mem _ (wb_last_mem b l)

private theorem wb_le_last : ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) →
    ∀ x ∈ a :: l, x ≤ wulffPolyLast a l
  | a, [], _, x, hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact le_rfl
  | a, b :: l, hP, x, hx => by
    have ih := wb_le_last b l hP.of_cons
    show x ≤ wulffPolyLast b l
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (List.rel_of_pairwise_cons hP (by simp)).le (ih b (by simp))
    · exact ih x hx

private theorem wb_dir_mod (ψ : ℝ) :
    wulffPolyDir (toIcoMod two_pi_pos 0 ψ) = wulffPolyDir ψ := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ψ = toIcoMod two_pi_pos 0 ψ + n * (2 * π) :=
    ⟨toIcoDiv two_pi_pos 0 ψ, by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  conv_rhs => rw [hn]
  simp only [wulffPolyDir, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Every finite set of edge directions is contained in an admissible angle list. -/
private theorem wb_angles (L : List (ℝ × ℝ)) : ∃ A : List ℝ, WulffPolyAngles A ∧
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
    have hlast := wb_le_last a l hP (3 * π / 2) ((hmem _).2 (hQ _ (by simp [Q])))
    have hlast' := (hS _ ((hmem _).1 (wb_last_mem a l))).2
    refine ⟨wb_gaps (a :: l) hP ?_, ?_, ?_⟩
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
    refine ⟨toIcoMod two_pi_pos 0 e.1, (hmem _).2 ?_, (wb_dir_mod e.1).symm⟩
    exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem he))

/-! ### The support function of a bounded set with `0` in its interior -/

private theorem wb_bdd (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (ψ : ℝ) :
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

private theorem wb_le (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (ψ : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ W) : wulffPolyCross p (wulffPolyDir ψ) ≤ wulffSetSupport W ψ :=
  le_csSup (wb_bdd W hW ψ) ⟨p, hp, rfl⟩

private theorem wb_pos (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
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
  have := wb_le W hW ψ p hp
  linarith

/-! ### Main theorems -/

/-- **Circumscribed polygon with the same support numbers.** For a bounded `W` with `0` in its
interior and any finite list of edges `L`, there is a convex closed polygon with admissible
directions and positive area whose vertex hull contains `W` and whose support function equals
`h_W` at the direction of every edge of `L`. -/
theorem wulff_body_circumscribed (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (L : List (ℝ × ℝ)) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) ∧
      (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      ∀ e ∈ L, wulffSetSupport (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) e.1 =
        wulffSetSupport W e.1 := by
  obtain ⟨A, hA, hdir⟩ := wb_angles L
  have hGA : (A.map fun φ => (φ, wulffSetSupport W φ)).map Prod.fst = A := by
    rw [List.map_map]; exact List.map_id' A
  have hGpos : ∀ g ∈ A.map (fun φ => (φ, wulffSetSupport W φ)), 0 < g.2 := by
    intro g hg
    obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hg
    exact wb_pos W hW h0 φ
  obtain ⟨w, K, hKG, hy, hY, hpos, hset, hgr⟩ :=
    wulff_tension_convexHull _ (by rw [hGA]; exact hA) hGpos
  have hKA : K.map Prod.fst = A := by
    rw [← hGA, ← hKG, List.map_map]; rfl
  have hsub : W ⊆ wulffTensionSet (A.map fun φ => (φ, wulffSetSupport W φ)) := by
    intro p hp g hg
    obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hg
    exact wb_le W hW φ p hp
  refine ⟨w, K, by rw [hKA]; exact hA, hy, hY, hpos, by rw [← hset]; exact hsub, ?_⟩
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

/-- **Wulff inequality for a general Wulff shape.** For a bounded `W` with `0` in its interior and
every closed polygonal walk `L` with nonnegative lengths and arbitrary edge directions,
`(2A(L)) · (2 · wulffOuterArea W) ≤ E_W(L)²`, where `E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` and `h_W` is the
support function (set supremum) of `W`. -/
theorem wulff_body_energy_sq (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * wulffOuterArea W) ≤
      wulffWalkSetEnergy W L ^ 2 := by
  obtain ⟨w, T, hA, hy, hY, hpos, hsub, hsupp⟩ := wulff_body_circumscribed W hW h0 L
  have hE : wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L = wulffWalkSetEnergy W L := by
    rw [wulff_halfplanes_eq_convexHull w T hA hy hY]
    unfold wulffWalkSetEnergy
    congr 1
    exact List.map_congr_left fun e he => by rw [hsupp e he]
  have key := wulff_halfplane_walk_energy_sq v w w T L hA hy hY hpos hL hclosed
  rw [hE] at key
  have hle : wulffOuterArea W ≤ wulffPolyShoelace w (wulffPolyEdgesY T) / 2 := by
    unfold wulffOuterArea
    refine csInf_le ⟨0, ?_⟩ ⟨w, T, hA, hy, hY, hpos, hsub, rfl⟩
    rintro a ⟨w', T', -, -, -, hpos', -, rfl⟩
    linarith
  have hnn : 0 ≤ wulffOuterArea W := by
    unfold wulffOuterArea
    apply Real.sInf_nonneg
    rintro a ⟨w', T', -, -, -, hpos', -, rfl⟩
    linarith
  rcases le_or_gt 0 (wulffPolyShoelace v (wulffWalkEdges L)) with hS | hS
  · calc wulffPolyShoelace v (wulffWalkEdges L) * (2 * wulffOuterArea W)
        ≤ wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T) :=
          mul_le_mul_of_nonneg_left (by linarith) hS
      _ ≤ _ := key
  · nlinarith [sq_nonneg (wulffWalkSetEnergy W L)]

/-- **Bridge to Lebesgue measure (conditional).** If every admissible convex closed polygon of
positive area has Lebesgue measure at most its shoelace area (`hPoly`, a fact about polygons only,
not proved here), then the Wulff inequality holds with the Lebesgue measure of `W`:
`(2A(L)) · (2 · |W|) ≤ E_W(L)²`. -/
theorem wulff_body_volume_energy_sq_of_polygon_area
    (hPoly : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) →
      (∀ t ∈ T, 0 ≤ t.2.2) → wulffPolyYSum T = 0 → 0 < wulffPolyShoelace w (wulffPolyEdgesY T) →
      MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ≤
        ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2))
    (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) ≤
      wulffWalkSetEnergy W L ^ 2 := by
  have hV : (MeasureTheory.volume W).toReal ≤ wulffOuterArea W := by
    obtain ⟨w, T, hA, hy, hY, hpos, hsub, -⟩ := wulff_body_circumscribed W hW h0 []
    unfold wulffOuterArea
    refine le_csInf ?_ ?_
    · exact ⟨_, w, T, hA, hy, hY, hpos, hsub, rfl⟩
    rintro a ⟨w', T', hA', hy', hY', hpos', hsub', rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal (by linarith)
      ((MeasureTheory.measure_mono hsub').trans (hPoly w' T' hA' hy' hY' hpos'))
  have key := wulff_body_energy_sq W hW h0 v L hL hclosed
  rcases le_or_gt 0 (wulffPolyShoelace v (wulffWalkEdges L)) with hS | hS
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hS) key
  · nlinarith [sq_nonneg (wulffWalkSetEnergy W L), ENNReal.toReal_nonneg (a := MeasureTheory.volume W)]

end Coelestis.Surface
