import Coelestis.Surface.WulffHullAreaGap

/-!
# SF-09 · Winding number of a closed polygonal path and the hull area floor

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffHullAreaGap`. For a closed
facet walk `L` (vertices `wulffWalkVerts v L`, shoelace sum `S = S(L)`, per-direction lengths `x`,
`Q(x)` the shoelace sum of the convex rearrangement, `δ = Q(x) − S`, vertex hull `K`), round 22
reduced the run-free hull stability to a hull area floor `S − f(δ) ≤ 2|K|`. This module builds the
winding-number function `w` of the walk and proves the step "floor from the winding inequality":
`2|K| ≥ S − δ/2` follows from the crystalline inequality `2 ∫ w² ≤ Q(x)`.

**Definition.** For a polygonal path through the points `vs`, `wulffWinding vs p ∈ ℤ` is the signed
number of crossings of the upward vertical ray from `p` with the segments: a segment `a → b`
counts `+1` if `b.1 ≤ p.1 < a.1` and `p` lies strictly below the line through `a, b`, `−1` if
`a.1 ≤ p.1 < b.1` and `p` lies below it, and `0` otherwise (vertical segments count `0`). It is
integer valued by construction and Lebesgue measurable.

**Results.**
* `wulff_winding_eventually_eq`: for a closed path, `w` is constant near every point off the path.
* `wulff_winding_eq_zero_of_not_mem_hull`: for a closed path, `w = 0` off the convex hull of the
  points (and, as a helper, outside the sup-norm ball containing them).
* `wulff_walk_winding_integral` (shoelace): for a closed walk `w` is integrable and `2 ∫ w = S(L)`.
* `wulff_winding_level_sets` (layer cake): the level sets `{w ≥ j}`, `{w ≤ −j}` (`j ≥ 1`) are
  measurable subsets of the hull and, with `N` segments,
  `∫ w² = ∑_{j=1}^{N} (2j − 1)(|{w ≥ j}| + |{w ≤ −j}|)`, `∫ w = ∑_{j=1}^{N} (|{w ≥ j}| − |{w ≤ −j}|)`.
* `wulff_winding_sq_le_of_level_energies`: if `Q > 0` and numbers `E^±ⱼ ≥ 0` satisfy
  `2Q |{w ≥ j}| ≤ (E⁺ⱼ)²`, `2Q |{w ≤ −j}| ≤ (E⁻ⱼ)²` and `∑ (E⁺ⱼ + E⁻ⱼ) ≤ Q`, then `2 ∫ w² ≤ Q` (via the
  nested-area inequality `∑ (2j − 1) aⱼ ≤ (∑ √aⱼ)²` for `a₁ ≥ a₂ ≥ ⋯ ≥ 0`).
* `wulff_walk_hull_floor_of_winding`: for a closed walk, `3 S ≤ 2 ∫ w² + 4 |K|`, i.e.
  `S − 2|K| ≤ (2 ∫ w² − S)/2` (from the integer inequality `3n ≤ n² + 2`).
* `wulff_walk_hull_stable_of_area_floor_uniform`: round 22's conditional hull stability with the
  constant uniform over `|xᵢ| ≤ M`, `Q(x) ≥ σ > 0` (from `wulff_walk_circumscribed_near_rearrangement_uniform`).
* `wulff_walk_hull_stable_of_winding_ineq`: the same, with the floor hypothesis replaced by
  `2 ∫ w² ≤ Q(x)` and `Q(x) < 3S` (floor `f = δ/2`).

**Assumptions.** Closed paths (last point equal to the first); for the local constancy, a point on
no segment. For the conditional theorems, the hypotheses of `wulff_walk_area_le`, `S > 0`, the family bounds
`|xᵢ| ≤ M`, `Q(x) ≥ σ > 0`, and either the floor or the winding inequality.

**Not covered.** The crystalline inequality `2 ∫ w² ≤ Q(x)` itself (numerically supported, round
22). By `wulff_winding_sq_le_of_level_energies` it reduces to a decomposition of the walk: closed
walks `L^±ⱼ` made of pieces of the edges of `L` (each piece used once), bounding `{w ≥ j}` resp.
`{w ≤ −j}` with `S(L^±ⱼ) = ±2|level set|`; then `E^±ⱼ` = their energies against `W = R(L)`
(additive, total `E_W(L) = Q(x)`) and the Wulff inequality for closed walks with arbitrary
directions (round 6) gives `2Q|level set| ≤ (E^±ⱼ)²`. That decomposition (splitting edges at
crossings, the jump `±1` of `w` across an edge, Euler decomposition) is not formalized. Hence the
hull area floor and the unconditional run-free hull stability remain open. The winding number is
not identified with `Complex`/covering-space notions of degree; only the properties above are
proved.

**Proof sketch.** Telescoping over consecutive points: `[b.1 ≤ t] − [a.1 ≤ t]` sums to `0` along a
closed path. Local constancy: near `p` every bracket and every "below the line" test is constant,
except brackets of vertices with abscissa `p.1`; to the right of `p` the count equals `w(p)`, to the
left it equals the count with strict brackets, and the difference of the two is a telescoping sum
of `[v.1 = p.1, p.2 < v.2]`, so it vanishes (a vertical segment through the line is handled by
`p ∉ segment`). Zero off the hull: separate `p` from the hull by a linear functional `f`, move `p`
along `d = ∇f`; the ray stays off the hull, `w` is continuous (locally constant) along it, hence
constant, and it is `0` far out. Shoelace: below a height `y0` under all points, each segment
contributes `±` the indicator of the region between `y0` and its line over a half-open abscissa
interval; Tonelli (`Measure.prod_apply`) gives the trapezoid area `(a.1 − b.1)((a.2 + b.2)/2 − y0)`,
and these sum to `S/2` by telescoping. Layer cake: `n² = ∑_{j<N} (2j + 1)[j < |n|]` for `|n| ≤ N`.
Floor: integrate `3w ≤ w² + 2·1_K` (integer inequality on `K`, `w = 0` off `K`). Level-set
energies: `√(2Q) ∑ √a^±ⱼ ≤ ∑ E^±ⱼ ≤ Q`, square, and the nested-area inequality (induction,
`∑_{j<m} √aⱼ ≥ m √aₘ`).

Catalogue: SF-09.

-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology

/-! ### Definitions -/

/-- Height at abscissa `t` of the line through `a` and `b` (any value if `a.1 = b.1`). -/
noncomputable def wulffEdgeHeight (a b : ℝ × ℝ) (t : ℝ) : ℝ :=
  a.2 + (t - a.1) / (b.1 - a.1) * (b.2 - a.2)

/-- Signed crossing of the upward vertical ray from `p` with the edge `a → b`: `+1` if the edge
runs leftwards over `p` (half-open abscissa range `b.1 ≤ p.1 < a.1`), `-1` if it runs rightwards
over `p` (`a.1 ≤ p.1 < b.1`), `0` otherwise (in particular for vertical edges). -/
noncomputable def wulffEdgeCrossing (a b p : ℝ × ℝ) : ℤ :=
  ((if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0)) *
    (if p.2 < wulffEdgeHeight a b p.1 then 1 else 0)

/-- Winding number of the polygonal path through the points `vs` (edges between consecutive points)
around `p`, as the signed number of crossings of the upward vertical ray from `p`. For a closed
path and `p` off the path it is the usual winding number. -/
noncomputable def wulffWinding (vs : List (ℝ × ℝ)) (p : ℝ × ℝ) : ℤ :=
  ((vs.zip vs.tail).map fun e => wulffEdgeCrossing e.1 e.2 p).sum

/-! ### Telescoping and elementary edge facts -/

theorem wwn_telescope {G : Type*} [AddCommGroup G] (g : ℝ × ℝ → G) :
    ∀ (a : ℝ × ℝ) (vs : List (ℝ × ℝ)),
      (((a :: vs).zip vs).map fun e => g e.2 - g e.1).sum = g (vs.getLastD a) - g a
  | a, [] => by simp
  | a, b :: vs => by
    have ih := wwn_telescope g b vs
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getLastD_cons] at ih ⊢
    rw [ih]; abel

theorem wwn_mem_zip {a : ℝ × ℝ} {vs : List (ℝ × ℝ)} {e : (ℝ × ℝ) × (ℝ × ℝ)}
    (he : e ∈ (a :: vs).zip vs) : e.1 ∈ a :: vs ∧ e.2 ∈ a :: vs := by
  have h := List.of_mem_zip (show (e.1, e.2) ∈ (a :: vs).zip vs from he)
  exact ⟨h.1, List.mem_cons_of_mem a h.2⟩

theorem wwn_height_left (a b : ℝ × ℝ) : wulffEdgeHeight a b a.1 = a.2 := by
  simp [wulffEdgeHeight]

theorem wwn_height_right (a b : ℝ × ℝ) (hab : a.1 ≠ b.1) : wulffEdgeHeight a b b.1 = b.2 := by
  have h : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  simp only [wulffEdgeHeight]
  field_simp
  ring

theorem wwn_height_cont (a b : ℝ × ℝ) : Continuous (wulffEdgeHeight a b) := by
  unfold wulffEdgeHeight
  fun_prop

/-- Inside the abscissa range of a non-vertical edge its height lies between the end heights. -/
theorem wwn_height_between (a b : ℝ × ℝ) (hab : a.1 ≠ b.1) (t : ℝ)
    (h1 : min a.1 b.1 ≤ t) (h2 : t ≤ max a.1 b.1) :
    min a.2 b.2 ≤ wulffEdgeHeight a b t ∧ wulffEdgeHeight a b t ≤ max a.2 b.2 := by
  set s := (t - a.1) / (b.1 - a.1) with hs
  have hs01 : 0 ≤ s ∧ s ≤ 1 := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
      have hd : 0 < b.1 - a.1 := by linarith
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
      have hd : b.1 - a.1 < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) hd.le, (div_le_one_of_neg hd).2 (by linarith)⟩
  have hh : wulffEdgeHeight a b t = a.2 + s * (b.2 - a.2) := rfl
  rw [hh]
  constructor
  · rcases le_total a.2 b.2 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total a.2 b.2 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- A point on the line of a non-vertical edge, inside its abscissa range, is on the segment. -/
theorem wwn_mem_segment_of_line (a b p : ℝ × ℝ) (hab : a.1 ≠ b.1)
    (h1 : min a.1 b.1 ≤ p.1) (h2 : p.1 ≤ max a.1 b.1) (hp : p.2 = wulffEdgeHeight a b p.1) :
    p ∈ segment ℝ a b := by
  set s := (p.1 - a.1) / (b.1 - a.1) with hs
  have hd : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hs01 : 0 ≤ s ∧ s ≤ 1 := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
      have hd : 0 < b.1 - a.1 := by linarith
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
      have hd : b.1 - a.1 < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) hd.le, (div_le_one_of_neg hd).2 (by linarith)⟩
  rw [segment_eq_image']
  refine ⟨s, ⟨hs01.1, hs01.2⟩, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hs]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    rw [hp]; rfl

/-- A point on a vertical edge's line, between the end heights, is on the segment. -/
theorem wwn_mem_segment_vert (a b p : ℝ × ℝ) (hab : a.1 = b.1) (hp1 : p.1 = a.1)
    (h1 : min a.2 b.2 ≤ p.2) (h2 : p.2 ≤ max a.2 b.2) : p ∈ segment ℝ a b := by
  rcases eq_or_ne a.2 b.2 with h | h
  · have : p = a := by
      ext
      · exact hp1
      · rw [h, min_self] at h1; rw [h, max_self] at h2; rw [h]; linarith
    rw [this]; exact left_mem_segment ℝ a b
  set s := (p.2 - a.2) / (b.2 - a.2) with hs
  have hd : b.2 - a.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hs01 : 0 ≤ s ∧ s ≤ 1 := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
      have hd : 0 < b.2 - a.2 := by linarith
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
      have hd : b.2 - a.2 < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) hd.le, (div_le_one_of_neg hd).2 (by linarith)⟩
  rw [segment_eq_image']
  refine ⟨s, ⟨hs01.1, hs01.2⟩, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    rw [← hab, hp1]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hs]
    field_simp
    ring

/-! ### Zero outside the bounding box -/

/-- The bracket difference of an edge vanishes outside its half-open abscissa range. -/
theorem wwn_crossing_bracket_ne (a b p : ℝ × ℝ)
    (h : ((if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0) : ℤ) ≠ 0) :
    a.1 ≠ b.1 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 := by
  by_cases hb : b.1 ≤ p.1 <;> by_cases ha : a.1 ≤ p.1 <;> simp only [hb, ha, ite_true, ite_false] at h
  · norm_num at h
  · refine ⟨fun e => ha (e ▸ hb), min_le_of_right_le hb, le_max_of_le_left (by linarith)⟩
  · refine ⟨fun e => hb (e ▸ ha), min_le_of_left_le ha, le_max_of_le_right (by linarith)⟩
  · norm_num at h

theorem wwn_crossing_right (a b p : ℝ × ℝ) (ha : p.1 < a.1) (hb : p.1 < b.1) :
    wulffEdgeCrossing a b p = 0 := by
  simp [wulffEdgeCrossing, not_le.2 ha, not_le.2 hb]

theorem wwn_crossing_left (a b p : ℝ × ℝ) (ha : a.1 ≤ p.1) (hb : b.1 ≤ p.1) :
    wulffEdgeCrossing a b p = 0 := by
  simp [wulffEdgeCrossing, ha, hb]

theorem wwn_crossing_above (a b p : ℝ × ℝ) (ha : a.2 ≤ p.2) (hb : b.2 ≤ p.2) :
    wulffEdgeCrossing a b p = 0 := by
  unfold wulffEdgeCrossing
  by_cases h : ((if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0) : ℤ) = 0
  · rw [h, zero_mul]
  obtain ⟨hab, h1, h2⟩ := wwn_crossing_bracket_ne a b p h
  have := (wwn_height_between a b hab p.1 h1 h2).2
  have : ¬ p.2 < wulffEdgeHeight a b p.1 := by
    rw [not_lt]; exact le_trans this (max_le ha hb)
  simp [this]

theorem wwn_crossing_below (a b p : ℝ × ℝ) (ha : p.2 < a.2) (hb : p.2 < b.2) :
    wulffEdgeCrossing a b p =
      (if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0) := by
  unfold wulffEdgeCrossing
  by_cases h : ((if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0) : ℤ) = 0
  · rw [h, zero_mul]
  obtain ⟨hab, h1, h2⟩ := wwn_crossing_bracket_ne a b p h
  have := (wwn_height_between a b hab p.1 h1 h2).1
  have : p.2 < wulffEdgeHeight a b p.1 := lt_of_lt_of_le (lt_min ha hb) this
  simp [this]

theorem wwn_sum_zero_of (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (p : ℝ × ℝ)
    (h : ∀ e ∈ (a :: vs).zip vs, wulffEdgeCrossing e.1 e.2 p = 0) :
    wulffWinding (a :: vs) p = 0 := by
  unfold wulffWinding
  simp only [List.tail_cons]
  rw [List.map_congr_left h]
  simp

/-- **The winding number vanishes far away.** For a closed path (last point equal to the first)
and a point `p` whose sup norm exceeds that of every vertex, the winding number is `0`. -/
theorem wulff_winding_eq_zero_far (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a)
    (p : ℝ × ℝ) (hp : ∀ u ∈ a :: vs, ‖u‖ < ‖p‖) : wulffWinding (a :: vs) p = 0 := by
  have hn : ‖p‖ = max |p.1| |p.2| := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hu1 : ∀ u ∈ a :: vs, |u.1| ≤ ‖u‖ := fun u _ => by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hu2 : ∀ u ∈ a :: vs, |u.2| ≤ ‖u‖ := fun u _ => by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rcases le_total |p.2| |p.1| with h12 | h21
  · rw [max_eq_left h12] at hn
    have hlt : ∀ u ∈ a :: vs, |u.1| < |p.1| := fun u hu => by
      have := hp u hu; have := hu1 u hu; linarith
    rcases le_total 0 p.1 with hs | hs
    · apply wwn_sum_zero_of
      intro e he
      obtain ⟨h1, h2⟩ := wwn_mem_zip he
      have l1 := hlt _ h1; have l2 := hlt _ h2
      rw [abs_of_nonneg hs] at l1 l2
      exact wwn_crossing_left _ _ _ (le_of_lt (lt_of_le_of_lt (le_abs_self _) l1))
        (le_of_lt (lt_of_le_of_lt (le_abs_self _) l2))
    · apply wwn_sum_zero_of
      intro e he
      obtain ⟨h1, h2⟩ := wwn_mem_zip he
      have l1 := hlt _ h1; have l2 := hlt _ h2
      rw [abs_of_nonpos hs] at l1 l2
      exact wwn_crossing_right _ _ _ (by linarith [neg_abs_le e.1.1])
        (by linarith [neg_abs_le e.2.1])
  · rw [max_eq_right h21] at hn
    have hlt : ∀ u ∈ a :: vs, |u.2| < |p.2| := fun u hu => by
      have := hp u hu; have := hu2 u hu; linarith
    rcases le_total 0 p.2 with hs | hs
    · apply wwn_sum_zero_of
      intro e he
      obtain ⟨h1, h2⟩ := wwn_mem_zip he
      have l1 := hlt _ h1; have l2 := hlt _ h2
      rw [abs_of_nonneg hs] at l1 l2
      exact wwn_crossing_above _ _ _ (le_of_lt (lt_of_le_of_lt (le_abs_self _) l1))
        (le_of_lt (lt_of_le_of_lt (le_abs_self _) l2))
    · obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℤ, g = fun v => if v.1 ≤ p.1 then 1 else 0 := ⟨_, rfl⟩
      show (((a :: vs).zip vs).map fun e => wulffEdgeCrossing e.1 e.2 p).sum = 0
      have : ∀ e ∈ (a :: vs).zip vs, wulffEdgeCrossing e.1 e.2 p = g e.2 - g e.1 := by
        intro e he
        obtain ⟨h1, h2⟩ := wwn_mem_zip he
        have l1 := hlt _ h1; have l2 := hlt _ h2
        rw [abs_of_nonpos hs] at l1 l2
        rw [hg]
        exact wwn_crossing_below _ _ _ (by linarith [neg_abs_le e.1.2])
          (by linarith [neg_abs_le e.2.2])
      rw [List.map_congr_left this, wwn_telescope, hcl, sub_self]

/-! ### Local constancy off the path -/

/-- Crossing with strict brackets (the limit from the left). -/
noncomputable def wwnCrossLt (a b p : ℝ × ℝ) : ℤ :=
  ((if b.1 < p.1 then 1 else 0) - (if a.1 < p.1 then 1 else 0)) *
    (if p.2 < wulffEdgeHeight a b p.1 then 1 else 0)

theorem wwn_bracket_eventually (x : ℝ) (p : ℝ × ℝ) :
    ∀ᶠ q in 𝓝 p, ((if x ≤ q.1 then 1 else 0) : ℤ) =
      if p.1 ≤ q.1 then (if x ≤ p.1 then 1 else 0) else (if x < p.1 then 1 else 0) := by
  rcases lt_trichotomy x p.1 with h | h | h
  · have : ∀ᶠ q in 𝓝 p, x < q.1 :=
      (continuous_fst.tendsto p).eventually (lt_mem_nhds h)
    filter_upwards [this] with q hq
    simp [hq.le, h, h.le]
  · refine Eventually.of_forall fun q => ?_
    by_cases hq : p.1 ≤ q.1 <;> simp [h, hq]
  · have : ∀ᶠ q in 𝓝 p, q.1 < x :=
      (continuous_fst.tendsto p).eventually (gt_mem_nhds h)
    filter_upwards [this] with q hq
    simp [not_le.2 hq, not_le.2 h, not_lt.2 h.le]

theorem wwn_crossing_eventually (a b p : ℝ × ℝ) (hp : p ∉ segment ℝ a b) :
    ∀ᶠ q in 𝓝 p, wulffEdgeCrossing a b q =
      if p.1 ≤ q.1 then wulffEdgeCrossing a b p else wwnCrossLt a b p := by
  unfold wulffEdgeCrossing wwnCrossLt
  rcases eq_or_ne a.1 b.1 with hab | hab
  · refine Eventually.of_forall fun q => ?_
    simp [hab]
  have hc : Continuous fun q : ℝ × ℝ => q.2 - wulffEdgeHeight a b q.1 :=
    continuous_snd.sub ((wwn_height_cont a b).comp continuous_fst)
  rcases lt_trichotomy p.2 (wulffEdgeHeight a b p.1) with h | h | h
  · have hev : ∀ᶠ q in 𝓝 p, q.2 < wulffEdgeHeight a b q.1 := by
      have := (hc.tendsto p).eventually (gt_mem_nhds (show p.2 - wulffEdgeHeight a b p.1 < 0 by
        linarith))
      exact this.mono fun q hq => by simpa [sub_neg] using hq
    filter_upwards [hev, wwn_bracket_eventually a.1 p, wwn_bracket_eventually b.1 p] with q hq ha hb
    rw [ha, hb]
    simp only [hq, h, ite_true, mul_one]
    split_ifs <;> rfl
  · -- `p` is on the line of the edge, hence outside its abscissa range
    have hout : p.1 < min a.1 b.1 ∨ max a.1 b.1 < p.1 := by
      by_contra hc'
      push Not at hc'
      exact hp (wwn_mem_segment_of_line a b p hab hc'.1 hc'.2 h)
    rcases hout with ho | ho
    · have : ∀ᶠ q in 𝓝 p, q.1 < min a.1 b.1 :=
        (continuous_fst.tendsto p).eventually (gt_mem_nhds ho)
      filter_upwards [this] with q hq
      have h1 : ¬ a.1 ≤ q.1 := not_le.2 (lt_of_lt_of_le hq (min_le_left _ _))
      have h2 : ¬ b.1 ≤ q.1 := not_le.2 (lt_of_lt_of_le hq (min_le_right _ _))
      have h3 : ¬ a.1 ≤ p.1 := not_le.2 (lt_of_lt_of_le ho (min_le_left _ _))
      have h4 : ¬ b.1 ≤ p.1 := not_le.2 (lt_of_lt_of_le ho (min_le_right _ _))
      have h5 : ¬ a.1 < p.1 := fun e => h3 e.le
      have h6 : ¬ b.1 < p.1 := fun e => h4 e.le
      simp [h1, h2, h3, h4, h5, h6]
    · have : ∀ᶠ q in 𝓝 p, max a.1 b.1 < q.1 :=
        (continuous_fst.tendsto p).eventually (lt_mem_nhds ho)
      filter_upwards [this] with q hq
      have h1 : a.1 ≤ q.1 := (le_max_left _ _).trans hq.le
      have h2 : b.1 ≤ q.1 := (le_max_right _ _).trans hq.le
      have h3 : a.1 < p.1 := lt_of_le_of_lt (le_max_left _ _) ho
      have h4 : b.1 < p.1 := lt_of_le_of_lt (le_max_right _ _) ho
      simp [h1, h2, h3, h4, h3.le, h4.le]
  · have hev : ∀ᶠ q in 𝓝 p, ¬ q.2 < wulffEdgeHeight a b q.1 := by
      have := (hc.tendsto p).eventually (lt_mem_nhds (show 0 < p.2 - wulffEdgeHeight a b p.1 by
        linarith))
      exact this.mono fun q hq => by rw [not_lt]; linarith
    filter_upwards [hev] with q hq
    simp only [hq, not_lt.2 h.le, ite_false, mul_zero]
    split_ifs <;> rfl

/-- The jump of the crossing count across the vertical line through `p`. -/
theorem wwn_crossing_jump (a b p : ℝ × ℝ) (hp : p ∉ segment ℝ a b) :
    wulffEdgeCrossing a b p - wwnCrossLt a b p =
      (if b.1 = p.1 ∧ p.2 < b.2 then 1 else 0) - (if a.1 = p.1 ∧ p.2 < a.2 then 1 else 0) := by
  unfold wulffEdgeCrossing wwnCrossLt
  rcases eq_or_ne a.1 b.1 with hab | hab
  · rcases eq_or_ne a.1 p.1 with hap | hap
    · -- vertical edge on the line through `p`: `p` is not between the end heights
      have hout : p.2 < min a.2 b.2 ∨ max a.2 b.2 < p.2 := by
        by_contra hc'
        push Not at hc'
        exact hp (wwn_mem_segment_vert a b p hab hap.symm hc'.1 hc'.2)
      have hbp : b.1 = p.1 := hab ▸ hap
      rcases hout with ho | ho
      · have h1 : p.2 < a.2 := lt_of_lt_of_le ho (min_le_left _ _)
        have h2 : p.2 < b.2 := lt_of_lt_of_le ho (min_le_right _ _)
        simp [hab, hbp, h1, h2]
      · have h1 : ¬ p.2 < a.2 := not_lt.2 ((le_max_left _ _).trans ho.le)
        have h2 : ¬ p.2 < b.2 := not_lt.2 ((le_max_right _ _).trans ho.le)
        simp [hab, h1, h2]
    · have hbp : b.1 ≠ p.1 := hab ▸ hap
      simp [hab, hbp]
  · rcases eq_or_ne b.1 p.1 with hbp | hbp
    · have hap : a.1 ≠ p.1 := fun e => hab (e.trans hbp.symm)
      have hh : wulffEdgeHeight a b p.1 = b.2 := by rw [← hbp]; exact wwn_height_right a b hab
      rw [hh]
      rcases lt_or_gt_of_ne hap with h | h
      · simp [hbp, hap, h, h.le]; split_ifs <;> norm_num
      · simp [hbp, hap, not_lt.2 h.le, not_le.2 h]
    · rcases eq_or_ne a.1 p.1 with hap | hap
      · have hh : wulffEdgeHeight a b p.1 = a.2 := by rw [← hap]; exact wwn_height_left a b
        rw [hh]
        rcases lt_or_gt_of_ne hbp with h | h
        · simp [hbp, hap, h, h.le]
        · simp [hbp, hap, not_lt.2 h.le, not_le.2 h]; split_ifs <;> norm_num
      · rcases lt_or_gt_of_ne hbp with h | h <;> rcases lt_or_gt_of_ne hap with h' | h' <;>
          simp [hbp, hap, h, h.le, h', h'.le, not_lt.2 h.le, not_le.2 h, not_lt.2 h'.le,
            not_le.2 h']

theorem wwn_sum_eventually (p : ℝ × ℝ) :
    ∀ E : List ((ℝ × ℝ) × (ℝ × ℝ)), (∀ e ∈ E, p ∉ segment ℝ e.1 e.2) →
      ∀ᶠ q in 𝓝 p, (E.map fun e => wulffEdgeCrossing e.1 e.2 q).sum =
        if p.1 ≤ q.1 then (E.map fun e => wulffEdgeCrossing e.1 e.2 p).sum
        else (E.map fun e => wwnCrossLt e.1 e.2 p).sum
  | [], _ => Eventually.of_forall fun q => by split_ifs <;> rfl
  | e :: E, h => by
    have h1 := wwn_crossing_eventually e.1 e.2 p (h e List.mem_cons_self)
    have h2 := wwn_sum_eventually p E fun e' he' => h e' (List.mem_cons_of_mem _ he')
    filter_upwards [h1, h2] with q hq1 hq2
    simp only [List.map_cons, List.sum_cons, hq1, hq2]
    split_ifs <;> rfl

theorem wwn_sum_map_sub {α : Type*} (f g : α → ℤ) : ∀ l : List α,
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | x :: l => by simp [wwn_sum_map_sub f g l]; abel

/-- **The winding number is locally constant off the path.** For a closed path and a point `p`
on none of its segments, the winding number is constant on a neighbourhood of `p`. -/
theorem wulff_winding_eventually_eq (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a)
    (p : ℝ × ℝ) (hp : ∀ e ∈ (a :: vs).zip vs, p ∉ segment ℝ e.1 e.2) :
    ∀ᶠ q in 𝓝 p, wulffWinding (a :: vs) q = wulffWinding (a :: vs) p := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℤ, g = fun v => if v.1 = p.1 ∧ p.2 < v.2 then 1 else 0 :=
    ⟨_, rfl⟩
  have hlt : (((a :: vs).zip vs).map fun e => wwnCrossLt e.1 e.2 p).sum =
      (((a :: vs).zip vs).map fun e => wulffEdgeCrossing e.1 e.2 p).sum := by
    have hj : ∀ e ∈ (a :: vs).zip vs, wwnCrossLt e.1 e.2 p =
        wulffEdgeCrossing e.1 e.2 p - (g e.2 - g e.1) := by
      intro e he
      rw [hg, ← wwn_crossing_jump e.1 e.2 p (hp e he)]; abel
    rw [List.map_congr_left hj, wwn_sum_map_sub, wwn_telescope, hcl, sub_self, sub_zero]
  filter_upwards [wwn_sum_eventually p _ hp] with q hq
  show (((a :: vs).zip vs).map fun e => wulffEdgeCrossing e.1 e.2 q).sum =
    (((a :: vs).zip vs).map fun e => wulffEdgeCrossing e.1 e.2 p).sum
  rw [hq]
  split_ifs
  · rfl
  · exact hlt


/-! ### Zero outside the convex hull of the points -/

theorem wwn_segment_subset (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (e : (ℝ × ℝ) × (ℝ × ℝ))
    (he : e ∈ (a :: vs).zip vs) : segment ℝ e.1 e.2 ⊆ convexHull ℝ {u | u ∈ a :: vs} :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (wwn_mem_zip he).1)
    (subset_convexHull ℝ _ (wwn_mem_zip he).2)

theorem wwn_norm_le_sum (l : List (ℝ × ℝ)) (u : ℝ × ℝ) (hu : u ∈ l) :
    ‖u‖ ≤ (l.map fun x => ‖x‖).sum :=
  List.single_le_sum (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _) _ (List.mem_map_of_mem hu)

/-- **The winding number vanishes off the convex hull.** For a closed path and a point outside the
convex hull of its points, the winding number is `0`. -/
theorem wulff_winding_eq_zero_of_not_mem_hull (a : ℝ × ℝ) (vs : List (ℝ × ℝ))
    (hcl : vs.getLastD a = a) (p : ℝ × ℝ) (hp : p ∉ convexHull ℝ {u | u ∈ a :: vs}) :
    wulffWinding (a :: vs) p = 0 := by
  have hKc : IsCompact (convexHull ℝ {u | u ∈ a :: vs}) :=
    (List.finite_toSet (a :: vs)).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hfK, hfp⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hKc.isClosed hp
  set d : ℝ × ℝ := (f (1, 0), f (0, 1)) with hd
  have hfd : 0 < f d := by
    rw [wuf_clm_apply f d]
    by_contra hneg
    push Not at hneg
    have h1 : f (1, 0) = 0 := by nlinarith [sq_nonneg (f (1, 0)), sq_nonneg (f (0, 1))]
    have h2 : f (0, 1) = 0 := by nlinarith [sq_nonneg (f (1, 0)), sq_nonneg (f (0, 1))]
    have ha := hfK a (subset_convexHull ℝ _ (List.mem_cons_self))
    rw [wuf_clm_apply f a, h1, h2] at ha
    rw [wuf_clm_apply f p, h1, h2] at hfp
    linarith
  set r : ℝ → ℝ × ℝ := fun s => p + s • d with hr
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hfr : ∀ s, f (r s) = f p + s * f d := fun s => by
    simp [hr, map_add, map_smul]
  have hoff : ∀ s, 0 ≤ s → ∀ e ∈ (a :: vs).zip vs, r s ∉ segment ℝ e.1 e.2 := by
    intro s hs e he hmem
    have h1 := hfK _ (wwn_segment_subset a vs e he hmem)
    rw [hfr] at h1
    nlinarith
  have hcont : ContinuousOn (fun s => wulffWinding (a :: vs) (r s)) (Ici 0) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have hev := (hrc.tendsto s).eventually
      (wulff_winding_eventually_eq a vs hcl (r s) (hoff s hs))
    exact continuousAt_const.congr (hev.mono fun _ h => h.symm)
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 fun h => by
    rw [h, map_zero] at hfd; exact lt_irrefl _ hfd
  set R := ((a :: vs).map fun x => ‖x‖).sum + ‖p‖ + 1 with hR
  have hR0 : 0 ≤ R := by
    have := wwn_norm_le_sum (a :: vs) a List.mem_cons_self
    have := norm_nonneg a
    have := norm_nonneg p
    linarith
  set s0 := R / ‖d‖ with hs0
  have hs00 : 0 ≤ s0 := div_nonneg hR0 hd0.le
  have hfar : ∀ w ∈ a :: vs, ‖w‖ < ‖r s0‖ := by
    intro w hw
    have h1 := wwn_norm_le_sum _ w hw
    have h2 : ‖s0 • d‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hs00, hs0, div_mul_cancel₀ _ hd0.ne']
    have h3 : ‖s0 • d‖ ≤ ‖r s0‖ + ‖p‖ := by
      calc ‖s0 • d‖ = ‖r s0 - p‖ := by simp [hr]
        _ ≤ ‖r s0‖ + ‖p‖ := norm_sub_le _ _
    linarith
  have h0 := wulff_winding_eq_zero_far a vs hcl (r s0) hfar
  have hc := isPreconnected_Ici.constant hcont (show (0 : ℝ) ∈ Ici (0 : ℝ) from Set.mem_Ici.2 (le_refl 0))
    (show s0 ∈ Ici (0 : ℝ) from hs00)
  have hr0 : r 0 = p := by simp [hr]
  simp only [hr0] at hc
  rw [hc, h0]

/-! ### Shoelace: the integral of the winding number is the signed area -/

/-- The region under the edge `a → b` above height `y0`, over the abscissae `[lo, hi)`. -/
def wwnRegion (a b : ℝ × ℝ) (y0 lo hi : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico lo hi ∧ p.2 ∈ Ico y0 (wulffEdgeHeight a b p.1)}

theorem wwn_region_meas (a b : ℝ × ℝ) (y0 lo hi : ℝ) : MeasurableSet (wwnRegion a b y0 lo hi) :=
  measurableSet_region_between_co (f := fun _ => y0) measurable_const
    (wwn_height_cont a b).measurable measurableSet_Ico

theorem wwn_region_volume (a b : ℝ × ℝ) (y0 lo hi : ℝ) :
    volume (wwnRegion a b y0 lo hi) =
      ∫⁻ t in Ico lo hi, ENNReal.ofReal (wulffEdgeHeight a b t - y0) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (wwn_region_meas a b y0 lo hi)]
  have h : (fun x => volume (Prod.mk x ⁻¹' wwnRegion a b y0 lo hi)) =
      (Ico lo hi).indicator fun x => ENNReal.ofReal (wulffEdgeHeight a b x - y0) := by
    funext x
    rw [indicator_apply]
    split_ifs with hx
    · have : Prod.mk x ⁻¹' wwnRegion a b y0 lo hi = Ico y0 (wulffEdgeHeight a b x) := by
        ext y; simp only [wwnRegion, mem_preimage, mem_ofPred_eq, mem_Ico] at hx ⊢; tauto
      rw [this, Real.volume_Ico]
    · have : Prod.mk x ⁻¹' wwnRegion a b y0 lo hi = ∅ := by
        ext y
        simp only [wwnRegion, mem_preimage, mem_ofPred_eq, mem_Ico, mem_empty_iff_false] at hx ⊢
        tauto
      rw [this, measure_empty]
  rw [h, lintegral_indicator measurableSet_Ico]

theorem wwn_integral_height (a b : ℝ × ℝ) (y0 lo hi : ℝ) :
    ∫ t in lo..hi, (wulffEdgeHeight a b t - y0) =
      (hi - lo) * ((wulffEdgeHeight a b lo + wulffEdgeHeight a b hi) / 2 - y0) := by
  set k := (b.2 - a.2) / (b.1 - a.1) with hk
  have e : (fun t => wulffEdgeHeight a b t - y0) = fun t => (a.2 - y0 - a.1 * k) + k * t := by
    funext t; simp only [wulffEdgeHeight, hk]; ring
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => k * t).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [wulffEdgeHeight, hk, smul_eq_mul]
  ring

theorem wwn_region_toReal (a b : ℝ × ℝ) (hab : a.1 ≠ b.1) (y0 lo hi : ℝ) (hle : lo ≤ hi)
    (hlo : lo = a.1 ∧ hi = b.1 ∨ lo = b.1 ∧ hi = a.1) (hya : y0 ≤ a.2) (hyb : y0 ≤ b.2) :
    volume (wwnRegion a b y0 lo hi) ≠ ⊤ ∧
      (volume (wwnRegion a b y0 lo hi)).toReal = (hi - lo) * ((a.2 + b.2) / 2 - y0) := by
  have hpos : ∀ t ∈ Ico lo hi, 0 ≤ wulffEdgeHeight a b t - y0 := by
    intro t ht
    have h1 : min a.1 b.1 ≤ t := by
      rcases hlo with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [← h1] <;> [exact min_le_of_left_le ht.1;
        exact min_le_of_right_le ht.1]
    have h2 : t ≤ max a.1 b.1 := by
      rcases hlo with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [← h2] <;> [exact le_max_of_le_right ht.2.le;
        exact le_max_of_le_left ht.2.le]
    have := (wwn_height_between a b hab t h1 h2).1
    have := le_min hya hyb
    linarith
  have hint : IntegrableOn (fun t => wulffEdgeHeight a b t - y0) (Ico lo hi) :=
    (((wwn_height_cont a b).sub continuous_const).integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ico lo hi)] fun t => wulffEdgeHeight a b t - y0 :=
    (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall hpos)
  rw [wwn_region_volume, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle, wwn_integral_height]
  rcases hlo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [wwn_height_left, wwn_height_right a b hab]
  · rw [wwn_height_left, wwn_height_right a b hab]; ring

/-- The signed contribution of the edge `a → b` to the winding number, cut at height `y0`. -/
noncomputable def wwnF (a b : ℝ × ℝ) (y0 : ℝ) : ℝ × ℝ → ℝ :=
  (wwnRegion a b y0 b.1 a.1).indicator 1 - (wwnRegion a b y0 a.1 b.1).indicator 1

theorem wwn_integral_edge (a b : ℝ × ℝ) (y0 : ℝ) (hya : y0 ≤ a.2) (hyb : y0 ≤ b.2) :
    Integrable (wwnF a b y0) ∧ ∫ p, wwnF a b y0 p = (a.1 - b.1) * ((a.2 + b.2) / 2 - y0) := by
  have hI : ∀ lo hi, volume (wwnRegion a b y0 lo hi) ≠ ⊤ →
      Integrable ((wwnRegion a b y0 lo hi).indicator (1 : ℝ × ℝ → ℝ)) := fun lo hi h =>
    (integrable_indicator_iff (wwn_region_meas a b y0 lo hi)).2 (integrableOn_const h)
  have hJ : ∀ lo hi, ∫ p, (wwnRegion a b y0 lo hi).indicator (1 : ℝ × ℝ → ℝ) p =
      (volume (wwnRegion a b y0 lo hi)).toReal := fun lo hi => by
    rw [integral_indicator_one (wwn_region_meas a b y0 lo hi), measureReal_def]
  have hE : ∀ lo hi, hi ≤ lo → wwnRegion a b y0 lo hi = ∅ := fun lo hi h => by
    ext p; simp only [wwnRegion, mem_ofPred_eq, mem_Ico, mem_empty_iff_false, iff_false]
    intro h'; linarith [h'.1.1, h'.1.2]
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · obtain ⟨h1, h2⟩ := wwn_region_toReal a b h.ne y0 a.1 b.1 h.le (Or.inl ⟨rfl, rfl⟩) hya hyb
    have hF : wwnF a b y0 = -(wwnRegion a b y0 a.1 b.1).indicator 1 := by
      unfold wwnF; rw [hE b.1 a.1 h.le]; funext p; simp
    rw [hF]
    refine ⟨(hI _ _ h1).neg, ?_⟩
    simp only [Pi.neg_apply]
    rw [integral_neg, hJ, h2]
    ring
  · unfold wwnF
    rw [hE b.1 a.1 h.le, hE a.1 b.1 h.ge]
    simp [h]
  · obtain ⟨h1, h2⟩ := wwn_region_toReal a b h.ne' y0 b.1 a.1 h.le (Or.inr ⟨rfl, rfl⟩) hya hyb
    have hF : wwnF a b y0 = (wwnRegion a b y0 b.1 a.1).indicator 1 := by
      unfold wwnF; rw [hE a.1 b.1 h.le]; funext p; simp
    rw [hF]
    exact ⟨hI _ _ h1, by rw [hJ, h2]⟩

theorem wwn_crossing_split (a b p : ℝ × ℝ) (y0 : ℝ) (hya : y0 ≤ a.2) (hyb : y0 ≤ b.2) :
    (wulffEdgeCrossing a b p : ℝ) = wwnF a b y0 p +
      ((if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0)) *
        (if p.2 < y0 then 1 else 0) := by
  have key : a.1 ≠ b.1 → min a.1 b.1 ≤ p.1 → p.1 ≤ max a.1 b.1 →
      y0 ≤ wulffEdgeHeight a b p.1 := fun hab h1 h2 =>
    le_trans (le_min hya hyb) (wwn_height_between a b hab p.1 h1 h2).1
  unfold wulffEdgeCrossing wwnF
  simp only [Pi.sub_apply, indicator_apply, wwnRegion, mem_ofPred_eq, mem_Ico, Pi.one_apply]
  push_cast
  by_cases hb : b.1 ≤ p.1 <;> by_cases ha : a.1 ≤ p.1
  · simp [hb, ha, not_lt.2 ha, not_lt.2 hb]
  · have hy := key (fun e => ha (e ▸ hb)) (min_le_of_right_le hb)
      (le_max_of_le_left (not_le.1 ha).le)
    have hlt := not_le.1 ha
    simp only [hb, ha, hlt, true_and, ite_true, ite_false, not_lt.2 hb, false_and]
    by_cases h1 : p.2 < y0 <;> by_cases h2 : p.2 < wulffEdgeHeight a b p.1 <;>
      simp [h1, h2] <;> linarith
  · have hy := key (fun e => hb (e ▸ ha)) (min_le_of_left_le ha)
      (le_max_of_le_right (not_le.1 hb).le)
    have hlt := not_le.1 hb
    simp only [hb, ha, hlt, true_and, ite_true, ite_false, not_lt.2 ha, false_and]
    by_cases h1 : p.2 < y0 <;> by_cases h2 : p.2 < wulffEdgeHeight a b p.1 <;>
      simp [h1, h2] <;> linarith
  · simp [hb, ha]

theorem wwn_sum_map_add {α : Type*} (f g : α → ℝ) : ∀ l : List α,
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: l => by simp [wwn_sum_map_add f g l]; ring

theorem wwn_winding_eq_sum (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a) (y0 : ℝ)
    (hy : ∀ u ∈ a :: vs, y0 ≤ u.2) (p : ℝ × ℝ) :
    (wulffWinding (a :: vs) p : ℝ) = (((a :: vs).zip vs).map fun e => wwnF e.1 e.2 y0 p).sum := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun v => if v.1 ≤ p.1 then 1 else 0 := ⟨_, rfl⟩
  have hs : ∀ e ∈ (a :: vs).zip vs, (wulffEdgeCrossing e.1 e.2 p : ℝ) =
      wwnF e.1 e.2 y0 p + (fun e : (ℝ × ℝ) × (ℝ × ℝ) => (g e.2 - g e.1) *
        (if p.2 < y0 then 1 else 0)) e := by
    intro e he
    rw [hg]
    exact wwn_crossing_split e.1 e.2 p y0 (hy _ (wwn_mem_zip he).1) (hy _ (wwn_mem_zip he).2)
  have ht : (((a :: vs).zip vs).map fun e : (ℝ × ℝ) × (ℝ × ℝ) =>
      (g e.2 - g e.1) * (if p.2 < y0 then (1 : ℝ) else 0)).sum = 0 := by
    by_cases hc : p.2 < y0
    · simp only [hc, ite_true, mul_one]; rw [wwn_telescope, hcl, sub_self]
    · simp [hc]
  unfold wulffWinding
  simp only [List.tail_cons]
  rw [Int.cast_list_sum, List.map_map]
  rw [show ((Int.cast : ℤ → ℝ) ∘ fun e : (ℝ × ℝ) × (ℝ × ℝ) => wulffEdgeCrossing e.1 e.2 p) =
    fun e => (wulffEdgeCrossing e.1 e.2 p : ℝ) from rfl]
  rw [List.map_congr_left hs, wwn_sum_map_add, ht, add_zero]

theorem wwn_integral_sum (y0 : ℝ) : ∀ E : List ((ℝ × ℝ) × (ℝ × ℝ)),
    (∀ e ∈ E, y0 ≤ e.1.2 ∧ y0 ≤ e.2.2) →
    Integrable (fun p => (E.map fun e => wwnF e.1 e.2 y0 p).sum) ∧
      ∫ p, (E.map fun e => wwnF e.1 e.2 y0 p).sum =
        (E.map fun e => (e.1.1 - e.2.1) * ((e.1.2 + e.2.2) / 2 - y0)).sum
  | [], _ => by simp
  | e :: E, h => by
    obtain ⟨hi, hv⟩ := wwn_integral_edge e.1 e.2 y0 (h e List.mem_cons_self).1
      (h e List.mem_cons_self).2
    obtain ⟨hi', hv'⟩ := wwn_integral_sum y0 E fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add hi', by rw [integral_add hi hi', hv, hv']⟩

/-- **Shoelace formula for the winding number.** For a closed path the winding number is
integrable and its integral is half the shoelace sum `∑ vₖ × vₖ₊₁` (the signed area). -/
theorem wulff_winding_integral (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a) :
    Integrable (fun p => (wulffWinding (a :: vs) p : ℝ)) ∧
      ∫ p, (wulffWinding (a :: vs) p : ℝ) =
        (((a :: vs).zip vs).map fun e => wulffPolyCross e.1 e.2).sum / 2 := by
  set y0 := -((a :: vs).map fun x => ‖x‖).sum with hy0
  have hy : ∀ u ∈ a :: vs, y0 ≤ u.2 := by
    intro u hu
    have h1 := wwn_norm_le_sum _ u hu
    have h2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    linarith [neg_abs_le u.2]
  have he : (fun p => (wulffWinding (a :: vs) p : ℝ)) =
      fun p => (((a :: vs).zip vs).map fun e => wwnF e.1 e.2 y0 p).sum :=
    funext (wwn_winding_eq_sum a vs hcl y0 hy)
  obtain ⟨hI, hV⟩ := wwn_integral_sum y0 ((a :: vs).zip vs) fun e he' =>
    ⟨hy _ (wwn_mem_zip he').1, hy _ (wwn_mem_zip he').2⟩
  rw [he]
  refine ⟨hI, ?_⟩
  rw [hV]
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun v => -(v.1 * v.2) / 2 + y0 * v.1 := ⟨_, rfl⟩
  have hs : ∀ e ∈ (a :: vs).zip vs, (e.1.1 - e.2.1) * ((e.1.2 + e.2.2) / 2 - y0) =
      wulffPolyCross e.1 e.2 / 2 + (g e.2 - g e.1) := by
    intro e _; rw [hg]; simp only [wulffPolyCross]; ring
  rw [List.map_congr_left hs, wwn_sum_map_add, wwn_telescope, hcl, sub_self, add_zero]
  simp only [div_eq_mul_inv, List.sum_map_mul_right]


/-! ### Boundedness and the integer floor inequality -/

theorem wwn_crossing_abs_le (a b p : ℝ × ℝ) : |wulffEdgeCrossing a b p| ≤ 1 := by
  unfold wulffEdgeCrossing
  split_ifs <;> norm_num

theorem wwn_abs_sum_le (p : ℝ × ℝ) : ∀ E : List ((ℝ × ℝ) × (ℝ × ℝ)),
    |(E.map fun e => wulffEdgeCrossing e.1 e.2 p).sum| ≤ E.length
  | [] => by simp
  | e :: E => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := wwn_crossing_abs_le e.1 e.2 p
    have h2 := wwn_abs_sum_le p E
    calc _ ≤ |wulffEdgeCrossing e.1 e.2 p| + |(E.map fun e => wulffEdgeCrossing e.1 e.2 p).sum| :=
          abs_add_le _ _
      _ ≤ _ := by linarith

/-- For an integer `n`, `3n ≤ n² + 2`, i.e. `(n − 1)(n − 2) ≥ 0`. -/
theorem wwn_int_floor (n : ℤ) : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 + 2 := by
  rcases le_or_gt n 1 with h | h
  · have h' : (n : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith
  · have h' : (2 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- **Integer floor inequality for the winding number.** For a closed path, with `K` the convex
hull of its points and `S` its shoelace sum, `w²` is integrable and `3 S ≤ 2 ∫ w² + 4 |K|`
(equivalently `S − 2|K| ≤ (2 ∫ w² − S)/2`). -/
theorem wulff_winding_floor (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a) :
    Integrable (fun p => (wulffWinding (a :: vs) p : ℝ) ^ 2) ∧
      3 * (((a :: vs).zip vs).map fun e => wulffPolyCross e.1 e.2).sum ≤
        2 * (∫ p, (wulffWinding (a :: vs) p : ℝ) ^ 2) +
          4 * (volume (convexHull ℝ {u | u ∈ a :: vs})).toReal := by
  obtain ⟨hw, hint⟩ := wulff_winding_integral a vs hcl
  set N : ℝ := (((a :: vs).zip vs).length : ℝ) with hN
  have hb : ∀ p, |(wulffWinding (a :: vs) p : ℝ)| ≤ N := by
    intro p
    have h2 : |wulffWinding (a :: vs) p| ≤ ((((a :: vs).zip vs).length : ℕ) : ℤ) :=
      wwn_abs_sum_le p ((a :: vs).zip vs)
    rw [← Int.cast_abs, hN]
    exact_mod_cast h2
  have hw2 : Integrable (fun p => (wulffWinding (a :: vs) p : ℝ) ^ 2) := by
    refine Integrable.mono' (hw.norm.const_mul N) (hw.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
    exact mul_le_mul_of_nonneg_right (hb p) (abs_nonneg _)
  set K := convexHull ℝ {u | u ∈ a :: vs} with hK
  have hKc : IsCompact K := (List.finite_toSet (a :: vs)).isCompact_convexHull (𝕜 := ℝ)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKi : Integrable (K.indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hKc.measure_lt_top.ne)
  have hpt : ∀ p, 3 * (wulffWinding (a :: vs) p : ℝ) ≤
      (wulffWinding (a :: vs) p : ℝ) ^ 2 + 2 * K.indicator (1 : ℝ × ℝ → ℝ) p := by
    intro p
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp, Pi.one_apply, mul_one]
      exact wwn_int_floor _
    · rw [wulff_winding_eq_zero_of_not_mem_hull a vs hcl p hp, indicator_of_notMem hp]
      simp
  have hmono := integral_mono (hw.const_mul 3) (hw2.add (hKi.const_mul 2)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hw2 (hKi.const_mul 2), integral_const_mul,
    integral_indicator_one hKm, measureReal_def, hint] at hmono
  have key : 3 * ((((a :: vs).zip vs).map fun e => wulffPolyCross e.1 e.2).sum / 2) ≤
      (∫ p, (wulffWinding (a :: vs) p : ℝ) ^ 2) + 2 * (volume K).toReal := hmono
  exact ⟨hw2, by linarith⟩

/-! ### Level sets of the winding number -/

theorem wwn_crossing_measurable (a b : ℝ × ℝ) :
    Measurable fun p => (wulffEdgeCrossing a b p : ℝ) := by
  have e : (fun p => (wulffEdgeCrossing a b p : ℝ)) = fun p =>
      ((if b.1 ≤ p.1 then (1 : ℝ) else 0) - (if a.1 ≤ p.1 then 1 else 0)) *
        (if p.2 < wulffEdgeHeight a b p.1 then 1 else 0) := by
    funext p; unfold wulffEdgeCrossing; push_cast; rfl
  rw [e]
  refine Measurable.mul (Measurable.sub ?_ ?_) ?_
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_snd
      ((wwn_height_cont a b).measurable.comp measurable_fst)) measurable_const measurable_const

theorem wwn_winding_measurable (vs : List (ℝ × ℝ)) :
    Measurable fun p => (wulffWinding vs p : ℝ) := by
  unfold wulffWinding
  generalize vs.zip vs.tail = E
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    exact (wwn_crossing_measurable e.1 e.2).add ih

/-- `∑_{j<N} (2j+1)[j < m] = min(m, N)²`. -/
theorem wwn_odd_sum (m : ℕ) : ∀ N : ℕ,
    (∑ j ∈ Finset.range N, if j < m then (2 * (j : ℝ) + 1) else 0) = (min m N : ℕ) ^ 2
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, wwn_odd_sum m N]
    rcases le_or_gt m N with h | h
    · rw [min_eq_left h, min_eq_left (Nat.le_succ_of_le h), ite_eq_right (not_lt.2 h)]; ring
    · rw [min_eq_right h.le, min_eq_right h, ite_eq_left h]; push_cast; ring

/-- `∑_{j<N} [j < m] = min(m, N)`. -/
theorem wwn_count_sum (m : ℕ) : ∀ N : ℕ,
    (∑ j ∈ Finset.range N, if j < m then (1 : ℝ) else 0) = (min m N : ℕ)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, wwn_count_sum m N]
    rcases le_or_gt m N with h | h
    · rw [min_eq_left h, min_eq_left (Nat.le_succ_of_le h), ite_eq_right (not_lt.2 h)]; ring
    · rw [min_eq_right h.le, min_eq_right h, ite_eq_left h]; push_cast; ring

/-- Layer-cake identities for an integer `n` with `|n| ≤ N`. -/
theorem wwn_int_layers (n : ℤ) (N : ℕ) (hn : |n| ≤ N) :
    (n : ℝ) ^ 2 = ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) *
        ((if ((j : ℤ) + 1 ≤ n) then 1 else 0) + (if n ≤ -((j : ℤ) + 1) then 1 else 0)) ∧
      (n : ℝ) = ∑ j ∈ Finset.range N,
        ((if ((j : ℤ) + 1 ≤ n) then (1 : ℝ) else 0) - (if n ≤ -((j : ℤ) + 1) then 1 else 0)) := by
  have hm' : (n.natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hn
  have hm : n.natAbs ≤ N := by exact_mod_cast hm'
  rcases le_total 0 n with h | h
  · have hb : ∀ j : ℕ, ((j : ℤ) + 1 ≤ n ↔ j < n.natAbs) := fun j => by omega
    have hc : ∀ j : ℕ, ¬ n ≤ -((j : ℤ) + 1) := fun j => by omega
    simp only [hb, hc, ite_false, add_zero, sub_zero, mul_ite, mul_one, mul_zero]
    rw [wwn_odd_sum, wwn_count_sum, min_eq_left hm]
    have : (n : ℝ) = (n.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]
    rw [this]; exact ⟨rfl, rfl⟩
  · have hb : ∀ j : ℕ, ¬ ((j : ℤ) + 1 ≤ n) ∨ n = 0 := fun j => by omega
    have hc : ∀ j : ℕ, (n ≤ -((j : ℤ) + 1) ↔ j < n.natAbs) := fun j => by omega
    have hb' : ∀ j : ℕ, ¬ ((j : ℤ) + 1 ≤ n) := fun j => by omega
    simp only [hb', hc, ite_false, zero_add, zero_sub, mul_ite, mul_one, mul_zero]
    rw [wwn_odd_sum, Finset.sum_neg_distrib, wwn_count_sum, min_eq_left hm]
    have : (n : ℝ) = -(n.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast h), neg_neg]
    rw [this]; exact ⟨by ring, rfl⟩

/-- **Level sets of the winding number (layer cake).** For a closed path with `N` segments,
`K` the convex hull of its points, the level sets `{w ≥ j}` and `{w ≤ −j}` (`j ≥ 1`) are
measurable subsets of `K`, and
`∫ w² = ∑_{j=1}^{N} (2j − 1) (|{w ≥ j}| + |{w ≤ −j}|)`, `∫ w = ∑_{j=1}^{N} (|{w ≥ j}| − |{w ≤ −j}|)`. -/
theorem wulff_winding_level_sets (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a) :
    (∀ j : ℤ, 1 ≤ j →
      MeasurableSet {p | j ≤ wulffWinding (a :: vs) p} ∧
      MeasurableSet {p | wulffWinding (a :: vs) p ≤ -j} ∧
      {p | j ≤ wulffWinding (a :: vs) p} ⊆ convexHull ℝ {u | u ∈ a :: vs} ∧
      {p | wulffWinding (a :: vs) p ≤ -j} ⊆ convexHull ℝ {u | u ∈ a :: vs}) ∧
    ∫ p, (wulffWinding (a :: vs) p : ℝ) ^ 2 =
      ∑ j ∈ Finset.range vs.length, (2 * ((j : ℝ) + 1) - 1) *
        ((volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal +
          (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal) ∧
    ∫ p, (wulffWinding (a :: vs) p : ℝ) =
      ∑ j ∈ Finset.range vs.length,
        ((volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal -
          (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal) := by
  set w := wulffWinding (a :: vs) with hw
  set K := convexHull ℝ {u | u ∈ a :: vs} with hK
  have hwm := wwn_winding_measurable (a :: vs)
  have hKc : IsCompact K := (List.finite_toSet (a :: vs)).isCompact_convexHull (𝕜 := ℝ)
  have hmP : ∀ j : ℤ, MeasurableSet {p | j ≤ w p} := fun j => by
    have : {p | j ≤ w p} = {p | (j : ℝ) ≤ (w p : ℝ)} := by ext p; simp
    rw [this]; exact measurableSet_le measurable_const hwm
  have hmN : ∀ j : ℤ, MeasurableSet {p | w p ≤ -j} := fun j => by
    have : {p | w p ≤ -j} = {p | (w p : ℝ) ≤ ((-j : ℤ) : ℝ)} := by
      ext p; simp only [mem_ofPred_eq]; constructor <;> intro h <;> exact_mod_cast h
    rw [this]; exact measurableSet_le hwm measurable_const
  have hsub : ∀ p, w p ≠ 0 → p ∈ K := fun p hp => by
    by_contra h; exact hp (wulff_winding_eq_zero_of_not_mem_hull a vs hcl p h)
  have hsP : ∀ j : ℤ, 1 ≤ j → {p | j ≤ w p} ⊆ K := fun j hj p hp =>
    hsub p (by simp only [mem_ofPred_eq] at hp; omega)
  have hsN : ∀ j : ℤ, 1 ≤ j → {p | w p ≤ -j} ⊆ K := fun j hj p hp =>
    hsub p (by simp only [mem_ofPred_eq] at hp; omega)
  refine ⟨fun j hj => ⟨hmP j, hmN j, hsP j hj, hsN j hj⟩, ?_⟩
  have hiP : ∀ j : ℕ, Integrable ({p | (j : ℤ) + 1 ≤ w p}.indicator (1 : ℝ × ℝ → ℝ)) := fun j =>
    (integrable_indicator_iff (hmP _)).2 (integrableOn_const
      ((measure_mono (hsP _ (by omega))).trans_lt hKc.measure_lt_top).ne)
  have hiN : ∀ j : ℕ, Integrable ({p | w p ≤ -((j : ℤ) + 1)}.indicator (1 : ℝ × ℝ → ℝ)) :=
    fun j => (integrable_indicator_iff (hmN _)).2 (integrableOn_const
      ((measure_mono (hsN _ (by omega))).trans_lt hKc.measure_lt_top).ne)
  have hN : ∀ p, |w p| ≤ (vs.length : ℤ) := fun p => by
    have h2 : |w p| ≤ ((((a :: vs).zip vs).length : ℕ) : ℤ) := wwn_abs_sum_le p ((a :: vs).zip vs)
    simpa using h2
  have hlay := fun p => wwn_int_layers (w p) vs.length (hN p)
  have e2 : (fun p => (w p : ℝ) ^ 2) = fun p => ∑ j ∈ Finset.range vs.length,
      (2 * ((j : ℝ) + 1) - 1) * ({p | (j : ℤ) + 1 ≤ w p}.indicator (1 : ℝ × ℝ → ℝ) p +
        {p | w p ≤ -((j : ℤ) + 1)}.indicator (1 : ℝ × ℝ → ℝ) p) := by
    funext p
    rw [(hlay p).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
    ring
  have e1 : (fun p => (w p : ℝ)) = fun p => ∑ j ∈ Finset.range vs.length,
      ({p | (j : ℤ) + 1 ≤ w p}.indicator (1 : ℝ × ℝ → ℝ) p -
        {p | w p ≤ -((j : ℤ) + 1)}.indicator (1 : ℝ × ℝ → ℝ) p) := by
    funext p
    rw [(hlay p).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  refine ⟨?_, ?_⟩
  · rw [e2, integral_finsetSum _ fun j _ => ?_]
    swap
    · exact ((hiP j).add (hiN j)).const_mul _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_add (hiP j) (hiN j), integral_indicator_one (hmP _),
      integral_indicator_one (hmN _), measureReal_def, measureReal_def]
  · rw [e1, integral_finsetSum _ fun j _ => ?_]
    swap
    · exact (hiP j).sub (hiN j)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub (hiP j) (hiN j), integral_indicator_one (hmP _),
      integral_indicator_one (hmN _), measureReal_def, measureReal_def]

/-- **Nested areas.** For `a₀ ≥ a₁ ≥ ⋯ ≥ 0`, `∑_{j<m} (2j + 1) aⱼ ≤ (∑_{j<m} √aⱼ)²`. -/
theorem wwn_nested_sqrt (a : ℕ → ℝ) (hnn : ∀ j, 0 ≤ a j) (hanti : ∀ i j, i ≤ j → a j ≤ a i) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, (2 * (j : ℝ) + 1) * a j) ≤
      (∑ j ∈ Finset.range m, Real.sqrt (a j)) ^ 2
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ih := wwn_nested_sqrt a hnn hanti m
    have hs : (m : ℝ) * Real.sqrt (a m) ≤ ∑ j ∈ Finset.range m, Real.sqrt (a j) := by
      have : ∑ _j ∈ Finset.range m, Real.sqrt (a m) ≤ ∑ j ∈ Finset.range m, Real.sqrt (a j) :=
        Finset.sum_le_sum fun j hj => Real.sqrt_le_sqrt (hanti j m (Finset.mem_range.1 hj).le)
      simpa using this
    have hsq : Real.sqrt (a m) ^ 2 = a m := Real.sq_sqrt (hnn m)
    have h0 : 0 ≤ Real.sqrt (a m) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hs h0]

/-- **Level-set energies give the winding inequality (algebraic step).** Let `Q > 0` and, for
`j < N`, nonnegative nested areas `a⁺ⱼ`, `a⁻ⱼ` (each family antitone in `j`) and nonnegative
energies `E⁺ⱼ`, `E⁻ⱼ` with the Wulff inequalities `2 Q a^±ⱼ ≤ (E^±ⱼ)²` and total energy
`∑ⱼ (E⁺ⱼ + E⁻ⱼ) ≤ Q`. Then `2 ∑_{j<N} (2j + 1)(a⁺ⱼ + a⁻ⱼ) ≤ Q`. -/
theorem wulff_level_energy_bound (Q : ℝ) (hQ : 0 < Q) (N : ℕ) (aP aN EP EN : ℕ → ℝ)
    (hP : ∀ j, 0 ≤ aP j) (hN : ∀ j, 0 ≤ aN j)
    (hPa : ∀ i j, i ≤ j → aP j ≤ aP i) (hNa : ∀ i j, i ≤ j → aN j ≤ aN i)
    (hE : ∀ j < N, 0 ≤ EP j ∧ 0 ≤ EN j ∧ 2 * Q * aP j ≤ EP j ^ 2 ∧ 2 * Q * aN j ≤ EN j ^ 2)
    (hsum : (∑ j ∈ Finset.range N, (EP j + EN j)) ≤ Q) :
    2 * (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * (aP j + aN j)) ≤ Q := by
  set sP := ∑ j ∈ Finset.range N, Real.sqrt (aP j)
  set sN := ∑ j ∈ Finset.range N, Real.sqrt (aN j)
  have hroot : ∀ a E : ℝ, 0 ≤ a → 0 ≤ E → 2 * Q * a ≤ E ^ 2 →
      Real.sqrt (2 * Q) * Real.sqrt a ≤ E := fun a E ha hE0 h => by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨hE0, h⟩
  have hsP : Real.sqrt (2 * Q) * (sP + sN) ≤ Q := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) hsum
    obtain ⟨h1, h2, h3, h4⟩ := hE j (Finset.mem_range.1 hj)
    exact add_le_add (hroot _ _ (hP j) h1 h3) (hroot _ _ (hN j) h2 h4)
  have hs0 : 0 ≤ sP + sN := add_nonneg (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  have hsq : 2 * Q * (sP + sN) ^ 2 ≤ Q ^ 2 := by
    have h2 : Real.sqrt (2 * Q) ^ 2 = 2 * Q := Real.sq_sqrt (by positivity)
    have := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hs0) hsP 2
    rw [mul_pow, h2] at this
    exact this
  have hS : 2 * (sP + sN) ^ 2 ≤ Q := by nlinarith
  have n1 := wwn_nested_sqrt aP hP hPa N
  have n2 := wwn_nested_sqrt aN hN hNa N
  have hsplit : (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * (aP j + aN j)) =
      (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * aP j) +
        ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * aN j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hP0 : 0 ≤ sP := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hN0 : 0 ≤ sN := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  rw [hsplit]
  nlinarith [mul_nonneg hP0 hN0]

/-- **The winding inequality from level-set energies.** For a closed path with `N` segments and
winding number `w`, let `Q > 0` and let `E⁺ⱼ, E⁻ⱼ ≥ 0` (`j < N`) satisfy the Wulff inequalities
`2 Q |{w ≥ j + 1}| ≤ (E⁺ⱼ)²`, `2 Q |{w ≤ −(j + 1)}| ≤ (E⁻ⱼ)²` and `∑ⱼ (E⁺ⱼ + E⁻ⱼ) ≤ Q`. Then
`2 ∫ w² ≤ Q`. (For a facet walk, `E^±ⱼ` are the energies, against `W = R(L)` with `2|W| = Q(x)`, of
closed walks bounding the level sets, made of pieces of the walk.) -/
theorem wulff_winding_sq_le_of_level_energies (a : ℝ × ℝ) (vs : List (ℝ × ℝ))
    (hcl : vs.getLastD a = a) (Q : ℝ) (hQ : 0 < Q) (EP EN : ℕ → ℝ)
    (hE : ∀ j < vs.length, 0 ≤ EP j ∧ 0 ≤ EN j ∧
      2 * Q * (volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal ≤ EP j ^ 2 ∧
      2 * Q * (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal ≤ EN j ^ 2)
    (hsum : (∑ j ∈ Finset.range vs.length, (EP j + EN j)) ≤ Q) :
    2 * (∫ p, (wulffWinding (a :: vs) p : ℝ) ^ 2) ≤ Q := by
  obtain ⟨hsets, hsq, -⟩ := wulff_winding_level_sets a vs hcl
  have hKc : IsCompact (convexHull ℝ {u | u ∈ a :: vs}) :=
    (List.finite_toSet (a :: vs)).isCompact_convexHull (𝕜 := ℝ)
  have hfinP : ∀ j : ℕ, volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p} ≠ ⊤ := fun j =>
    ((measure_mono (hsets _ (by omega)).2.2.1).trans_lt hKc.measure_lt_top).ne
  have hfinN : ∀ j : ℕ, volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)} ≠ ⊤ := fun j =>
    ((measure_mono (hsets _ (by omega)).2.2.2).trans_lt hKc.measure_lt_top).ne
  have key := wulff_level_energy_bound Q hQ vs.length
    (fun j => (volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal)
    (fun j => (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal) EP EN
    (fun j => ENNReal.toReal_nonneg) (fun j => ENNReal.toReal_nonneg)
    (fun i j hij => ENNReal.toReal_mono (hfinP i) (measure_mono fun p hp => by
      simp only [mem_ofPred_eq] at hp ⊢; omega))
    (fun i j hij => ENNReal.toReal_mono (hfinN i) (measure_mono fun p hp => by
      simp only [mem_ofPred_eq] at hp ⊢; omega))
    hE hsum
  rw [hsq]
  have e : (∑ j ∈ Finset.range vs.length, (2 * ((j : ℝ) + 1) - 1) *
      ((volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal +
        (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal)) =
      ∑ j ∈ Finset.range vs.length, (2 * (j : ℝ) + 1) *
        ((volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal +
          (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact key

/-! ### Closed facet walks -/

theorem wwn_walk_verts_cons (v : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkVerts v L = v :: (wulffWalkVerts v L).tail := by
  cases L <;> rfl

theorem wwn_walk_last : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)),
    (wulffWalkVerts v L).tail.getLastD v = v + wulffWalkSum L
  | v, [] => by simp [wulffWalkVerts, wulffWalkSum, wulffWalkEdges]
  | v, e :: L => by
    have ih := wwn_walk_last (v + wulffWalkVec e) L
    rw [wwn_walk_verts_cons] at ih
    simp only [List.tail_cons] at ih
    simp only [wulffWalkVerts, List.tail_cons]
    rw [wwn_walk_verts_cons, List.getLastD_cons, ih]
    simp [wulffWalkSum, wulffWalkEdges, add_assoc]

theorem wwn_walk_shoelace : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)),
    wulffPolyShoelace v (wulffWalkEdges L) =
      (((wulffWalkVerts v L).zip (wulffWalkVerts v L).tail).map
        fun e => wulffPolyCross e.1 e.2).sum
  | v, [] => by simp [wulffPolyShoelace, wulffWalkEdges, wulffWalkVerts]
  | v, e :: L => by
    have ih := wwn_walk_shoelace (v + wulffWalkVec e) L
    simp only [wulffWalkEdges, List.map_cons, wulffPolyShoelace] at ih ⊢
    rw [ih]
    simp only [wulffWalkVerts, List.tail_cons]
    rw [wwn_walk_verts_cons (v + wulffWalkVec e) L]
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.tail_cons]

theorem wwn_walk_closed (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (hcl : wulffWalkSum L = 0) :
    ∃ rest : List (ℝ × ℝ), wulffWalkVerts v L = v :: rest ∧ rest.getLastD v = v := by
  refine ⟨_, wwn_walk_verts_cons v L, ?_⟩
  rw [wwn_walk_last, hcl, add_zero]

/-- **Shoelace formula for closed facet walks.** For a closed walk the winding number `w` of its
vertex path is integrable and `2 ∫ w = S(L)`. -/
theorem wulff_walk_winding_integral (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (hcl : wulffWalkSum L = 0) :
    Integrable (fun p => (wulffWinding (wulffWalkVerts v L) p : ℝ)) ∧
      2 * ∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) =
        wulffPolyShoelace v (wulffWalkEdges L) := by
  rw [wwn_walk_shoelace]
  obtain ⟨rest, hr, hl⟩ := wwn_walk_closed v L hcl
  rw [hr]
  obtain ⟨h1, h2⟩ := wulff_winding_integral v rest hl
  exact ⟨h1, by rw [h2, List.tail_cons]; ring⟩

/-- **Hull floor from the winding number.** For a closed facet walk with vertex hull `K`, the
square of the winding number is integrable and `3 S(L) ≤ 2 ∫ w² + 4 |K|`, i.e.
`S − 2|K| ≤ (2 ∫ w² − S)/2`. Hence the hull area floor `2|K| ≥ S − δ/2` follows from
`2 ∫ w² ≤ Q(x)`. -/
theorem wulff_walk_hull_floor_of_winding (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hcl : wulffWalkSum L = 0) :
    Integrable (fun p => (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) ∧
      3 * wulffPolyShoelace v (wulffWalkEdges L) ≤
        2 * (∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) +
          4 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal := by
  rw [wwn_walk_shoelace]
  obtain ⟨rest, hr, hl⟩ := wwn_walk_closed v L hcl
  rw [hr, List.tail_cons]
  exact wulff_winding_floor v rest hl

/-! ### Uniform conditional hull stability -/

/-! Helpers copied from round 22 (private there; merge at placement). -/

private theorem wwn_poly_verts_add : ∀ (U : List (ℝ × ℝ × ℝ)) (a b : ℝ × ℝ),
    wulffPolyVerts (a + b) U = (wulffPolyVerts b U).map (a + ·)
  | [], _, _ => rfl
  | t :: U, a, b => by
    simp only [wulffPolyVerts, List.map_cons]
    rw [show a + b + t.2.2 • wulffPolyDir t.1 = a + (b + t.2.2 • wulffPolyDir t.1) from
      add_assoc _ _ _, wwn_poly_verts_add U]

private theorem wwn_hull_poly_vadd (a : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)) :
    convexHull ℝ {u | u ∈ wulffPolyVerts a U} = a +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts 0 U} := by
  have h := wwn_poly_verts_add U a 0
  rw [add_zero] at h
  rw [← convexHull_vadd, h]
  congr 1
  ext u
  simp [Set.mem_vadd_set]

private theorem wwn_verts_congr : ∀ (U T : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ),
    U.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      wulffPolyVerts b U = wulffPolyVerts b T
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: U, t :: T, b, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [wulffPolyVerts]
    rw [h1, h2, wwn_verts_congr U T _ h3]

/-- Points of a convex facet polygon with nonnegative lengths `zᵢ` started at `w` lie within
`∑ zᵢ` of `w` (sup norm). -/
private theorem wwn_hull_bound (Z : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ) (hz : ∀ t ∈ Z, 0 ≤ t.2.2) :
    ∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z}, ‖p - w‖ ≤ (Z.map fun t => t.2.2).sum := by
  intro p hp
  have hU : wulffPolyVerts 0 (wulffPolyDiagX (wulffPolySwap Z)) = wulffPolyVerts 0 Z :=
    wwn_verts_congr _ _ 0 (by simp [wulffPolyDiagX, wulffPolySwap, List.map_map, Function.comp_def])
  have hL := (wulff_poly_hull_lipschitz 0 (wulffPolySwap Z) 0 0).1
  rw [hU] at hL
  rw [wwn_hull_poly_vadd w, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
  obtain ⟨q, -, hq⟩ := hL _ hp
  simp only [zero_smul, sub_zero, sub_self, norm_zero, zero_add, zero_mul] at hq
  have hs : ((wulffPolySwap Z).map fun t => |t.2.1|).sum = (Z.map fun t => t.2.2).sum := by
    have e : (wulffPolySwap Z).map (fun t => |t.2.1|) = Z.map (fun t => |t.2.2|) := by
      simp [wulffPolySwap, List.map_map, Function.comp_def]
    rw [e]
    congr 1
    exact List.map_congr_left fun t ht => abs_of_nonneg (hz t ht)
  rw [hs] at hq
  rwa [show p - w = -w + p by abel]

/-- **Run-free hull stability, conditional on the hull area floor, with a uniform constant.** For
admissible angles `φs`, a box bound `M` and a floor `σ > 0` there is `C > 0` such that for every
facet list `T` on `φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ`, every closed facet walk with lengths `x`
(hypotheses of `wulff_walk_area_le`), `S(L) > 0`, and an area floor `S − f ≤ 2|K|` with `S − f > 0` (`K` the vertex
hull) has a circumscribed facet polygon `P_H` (lengths `zᵢ ≥ 0`, `wulff_walk_circumscribed_facet_polygon`) with
`Q(z) Q(x) ≤ (S + |T|δ/2)²`, and for `λ = B(x,z)/Q(x)`, `η = ∑ᵢ |zᵢ − λ xᵢ|`:
`C η² ≤ (S + |T|δ/2)² − (S − f) Q(x)`; every point of `K` is within `η` of `(w − λ v') + λ R(L)`, and
every point of `(w − λ v') + λ R(L)` is within `η + 4 (∑ zᵢ) √((Q(z) − (S − f))/(S − f))` of `K`
(sup norm). The floor is a hypothesis. -/
theorem wulff_walk_hull_stable_of_area_floor_uniform (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)) (f : ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      0 < wulffPolyShoelace v (wulffWalkEdges L) - f →
      wulffPolyShoelace v (wulffWalkEdges L) - f ≤
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧
        wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ≤
          (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
            (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              (wulffPolyShoelace v (wulffWalkEdges L) - f) * wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η + 4 * (Z.map fun t => t.2.2).sum *
                Real.sqrt ((wulffPolyShoelace w (wulffPolyEdgesY Z) -
                  (wulffPolyShoelace v (wulffWalkEdges L) - f)) /
                  (wulffPolyShoelace v (wulffWalkEdges L) - f))) := by
  obtain ⟨C, hC, h59⟩ := wulff_walk_circumscribed_near_rearrangement_uniform φs hA M σ hσ
  refine ⟨C, hC, ?_⟩
  intro T hT hM hσQ v v' L f hL hdir hlen hclosed hpos hsf hfloor
  have hA' : WulffPolyAngles (T.map Prod.fst) := hT ▸ hA
  obtain ⟨hX, hle⟩ := wulff_walk_area_le v v T L hA' hL hdir hlen hclosed
  rw [wulffPolyShoelace_eq_mixed v T hX] at hle
  obtain ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, -, hH⟩ :=
    h59 T hT hM hσQ v v' L hL hdir hlen hclosed hpos
  set S := wulffPolyShoelace v (wulffWalkEdges L) with hSdef
  set Qx := wulffPolyMixed (wulffPolyDiagX T) with hQxdef
  set Qz := wulffPolyShoelace w (wulffPolyEdgesY Z) with hQzdef
  set K := convexHull ℝ {u | u ∈ wulffWalkVerts v L} with hKdef
  set P := convexHull ℝ {u | u ∈ wulffPolyVerts w Z} with hPdef
  have hQx : 0 < Qx := lt_of_lt_of_le hpos hle
  have hR0 := (hH _ _ rfl rfl).1
  have hQzQx : Qz * Qx ≤ (S + T.length * (Qx - S) / 2) ^ 2 := by
    have h0 : 0 ≤ C * ((Z.map fun t => |t.2.2 - wulffPolyMixed Z / Qx * t.2.1|).sum) ^ 2 :=
      mul_nonneg hC.le (sq_nonneg _)
    linarith
  have hfQ : (S - f) * Qx ≤ Qz * Qx := mul_le_mul_of_nonneg_right (by linarith) hQx.le
  refine ⟨w, Z, hZx, hzZ, hQzQx, ?_⟩
  intro lam η hlam hη
  obtain ⟨h1, h2, h3⟩ := hH lam η hlam hη
  refine ⟨by linarith, fun k hk => h2 k (hKsub hk), ?_⟩
  intro q hq
  obtain ⟨p, hp, hpq⟩ := h3 q hq
  -- the area-gap lemma for `K ⊆ P`
  have hKc : IsCompact K := (List.finite_toSet (wulffWalkVerts v L)).isCompact_convexHull ℝ
  set Zs := (Z.map fun t => t.2.2).sum with hZs
  have hD : ∀ a ∈ P, ∀ b ∈ P, ‖a - b‖ ≤ 2 * Zs := by
    intro a ha b hb
    have e1 := wwn_hull_bound Z w hzZ a ha
    have e2 := wwn_hull_bound Z w hzZ b hb
    calc ‖a - b‖ = ‖(a - w) - (b - w)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖a - w‖ + ‖b - w‖ := norm_sub_le _ _
      _ ≤ 2 * Zs := by linarith
  have hKpos : 0 < (volume K).toReal := by linarith
  obtain ⟨k, hk, hpk⟩ := convex_hausdorff_of_area_gap K P hKc (convex_convexHull ℝ _)
    (convex_convexHull ℝ _) hKsub (2 * Zs) hD hKpos p hp
  -- `|P| = Q(z)/2`
  have hAZ : WulffPolyAngles (Z.map Prod.fst) := by
    have : Z.map Prod.fst = T.map Prod.fst := by
      have := congrArg (List.map Prod.fst) hZx
      simpa [List.map_map, Function.comp_def] using this
    rw [this]; exact hA'
  have hQz0 : 0 < Qz := by linarith
  have hvolP : (volume P).toReal = Qz / 2 := by
    rw [hPdef, wulff_polygon_volume_eq w Z hAZ hzZ hYZ hQz0, ENNReal.toReal_ofReal (by linarith)]
  rw [hvolP] at hpk
  set a := (volume K).toReal with ha
  have hratio : (Qz / 2 - a) / a ≤ (Qz - (S - f)) / (S - f) := by
    rw [div_le_div_iff₀ hKpos hsf]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hratio
  have hZs0 : 0 ≤ Zs := List.sum_nonneg fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact hzZ t ht
  have hr : 2 * (2 * Zs) * Real.sqrt ((Qz / 2 - a) / a) ≤
      4 * Zs * Real.sqrt ((Qz - (S - f)) / (S - f)) := by
    have : 2 * (2 * Zs) = 4 * Zs := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  refine ⟨k, hk, ?_⟩
  calc ‖k - ((w - lam • v') + lam • q)‖ = ‖(p - ((w - lam • v') + lam • q)) - (p - k)‖ := by
        congr 1; abel
    _ ≤ ‖p - ((w - lam • v') + lam • q)‖ + ‖p - k‖ := norm_sub_le _ _
    _ ≤ η + 4 * Zs * Real.sqrt ((Qz - (S - f)) / (S - f)) := by linarith

/-- **Run-free hull stability, conditional on the winding-number inequality.** Under the
hypotheses of `wulff_walk_hull_stable_of_area_floor_uniform` without the floor, but with the
crystalline inequality `2 ∫ w² ≤ Q(x)` for the winding number `w` of the walk and `Q(x) < 3 S(L)`,
the hull area floor `S − δ/2 ≤ 2|K|` holds (`δ = Q(x) − S`), and so does the conclusion of
`wulff_walk_hull_stable_of_area_floor_uniform` with `f = δ/2`. The winding inequality is the one
input not proved here. -/
theorem wulff_walk_hull_stable_of_winding_ineq (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyMixed (wulffPolyDiagX T) < 3 * wulffPolyShoelace v (wulffWalkEdges L) →
      2 * (∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) ≤ wulffPolyMixed (wulffPolyDiagX T) →
      wulffPolyShoelace v (wulffWalkEdges L) - (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 ≤
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ∧
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧
        wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ≤
          (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
            (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) *
                wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η + 4 * (Z.map fun t => t.2.2).sum *
                Real.sqrt ((wulffPolyShoelace w (wulffPolyEdgesY Z) -
                  (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2)) /
                  (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2))) := by
  obtain ⟨C, hC, hU⟩ := wulff_walk_hull_stable_of_area_floor_uniform φs hA M σ hσ
  refine ⟨C, hC, ?_⟩
  intro T hT hM hσQ v v' L hL hdir hlen hclosed hpos h3 hwind
  have hfl := (wulff_walk_hull_floor_of_winding v L hclosed).2
  have hfloor : wulffPolyShoelace v (wulffWalkEdges L) - (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 ≤ 2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal := by
    linarith
  exact ⟨hfloor, hU T hT hM hσQ v v' L _ hL hdir hlen hclosed hpos (by linarith) hfloor⟩

end Coelestis.Surface
