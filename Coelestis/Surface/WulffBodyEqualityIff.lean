import Coelestis.Surface.WulffBodyEquality

/-!
# SF-09 · Exact Lebesgue area of a convex polygon and the equality case as an equivalence

**Theory.** Planar Wulff inequality with Lebesgue area (`Surface.WulffPolygonVolume`, SF-09.12) and
its equality case (`Surface.WulffBodyEquality`, `wulff_body_volume_energy_eq`). Round 8 proved only that an admissible
convex polygon has Lebesgue measure at most half its shoelace sum; this module proves equality and
uses it for the converse of `wulff_body_volume_energy_eq`.

**Results.**
* `wulff_polygon_volume_eq`: for an admissible convex closed polygon (facet angles as in
  `WulffPolyAngles`, edge lengths `yᵢ ≥ 0`, `∑ yᵢdᵢ = 0`, positive shoelace sum) the convex hull of
  its vertices has Lebesgue measure exactly half the shoelace sum.
* `wulff_polygon_volume_energy_eq_of_dilate`: if `W` is such a polygon and a closed walk `L` has
  its edges in the facet directions of `W`, total length `k yᵢ` in direction `φᵢ`, and shoelace sum
  `k² · 2A(W)` (the area of its convex rearrangement `k W`), then `(2A(L)) · (2|W|) = E_W(L)²`.
* `wulff_body_volume_energy_eq_iff`: for compact `W` with `0 ∈ interior W` and a closed walk with
  `ℓₖ ≥ 0` and positive area, equality in the Lebesgue-area Wulff inequality holds if and only if
  `W` is such a polygon, the per-direction lengths of `L` are `k > 0` times its edge lengths, and
  `2A(L) = k² · 2A(W)`.

**Assumptions.** As in SF-09.12. In the equivalence the condition `2A(L) = k² · 2A(W)`
cannot be dropped: a non-convex walk with the same per-direction lengths has a smaller area
(rearrangement inequality `wulff_walk_area_le`) and gives a strict inequality.

**Not covered.** That a walk satisfying the right-hand side traces `c + k W`, i.e. that the convex
hull of its vertices is a translate of `k W` (equality case of the rearrangement inequality `wulff_walk_area_le`,
not proved); curved competitors; dimension three.

**Proof sketch.** Lower bound `|P| ≥ Q(y)/2` (with `Q(y)` the shoelace sum) by induction on the
number of edges. Triangles and quadrilaterals: the fan triangles `(w, v₁, v₂)` and `(w, v₂, v₃)` lie
in `P` (every half-plane is convex), on opposite sides of the line `w v₂`, and a triangle has
measure at least half its cross product (image of the unit triangle, which contains a region
between two graphs of area `1/2`). Five or more edges: as in round 1, some interior corner `b` has
`φ_c − φ_a < π`; deleting edge `b` and extending its neighbours gives an admissible polygon `P'`
with `Q(P') = Q(P) + αβ sin(φ_c − φ_a) y_b²` (round 1's `mixed_cut`), and `P' ⊆ P ∪ Δ` for the
corner triangle `Δ` of area exactly that increment, so `|P| ≥ |P'| − |Δ| ≥ Q(P)/2`. Round 8 gives
the upper bound. The energy of `L` against `W` is `k Q(y)` (rounds 5, 6 and the mixed-form identity
of round 1); equality then reduces to `2A(L) · Q(y) = k² Q(y)²`.

Proof author: Claude Opus 5.5 medium. Catalogue: SF-09 (numbering proposed after `wulff_body_volume_energy_eq`).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-! ### Exact lower bounds for triangles -/

theorem wpe_unit_ge : ENNReal.ofReal (1 / 2) ≤ MeasureTheory.volume wpvUnit := by
  have hsub : regionBetween (fun _ : ℝ => (0 : ℝ)) (fun s => 1 - s) (Set.Icc 0 1) ⊆ wpvUnit := by
    rintro ⟨s, t⟩ ⟨⟨hs, -⟩, ht1, ht2⟩
    have h1 : (0 : ℝ) < t := ht1
    have h2 : t < 1 - s := ht2
    exact ⟨hs, h1.le, by show s + t ≤ 1; linarith⟩
  have hv : MeasureTheory.volume
      (regionBetween (fun _ : ℝ => (0 : ℝ)) (fun s => 1 - s) (Set.Icc 0 1)) =
      ENNReal.ofReal (1 / 2) := by
    rw [MeasureTheory.Measure.volume_eq_prod, volume_regionBetween_eq_integral
      continuous_const.integrableOn_Icc
      ((by fun_prop : Continuous fun s : ℝ => 1 - s).integrableOn_Icc) measurableSet_Icc
      (fun x hx => by linarith [hx.2])]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hf : ((fun s : ℝ => 1 - s) - fun _ : ℝ => (0 : ℝ) : ℝ → ℝ) = fun y => 1 - y := by
      funext y; simp only [Pi.sub_apply, sub_zero]
    rw [hf]
    show ∫ x in (0 : ℝ)..1, (1 - x) = _
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (continuous_id'.intervalIntegrable 0 1), integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  exact hv.symm.le.trans (MeasureTheory.measure_mono hsub)

/-- A triangle has Lebesgue measure at least half the absolute cross product of its sides. -/
theorem wpe_tri_ge (a b c : ℝ × ℝ) :
    ENNReal.ofReal (|wulffPolyCross (b - a) (c - a)| / 2) ≤
      MeasureTheory.volume (wpvTri a b c) := by
  have : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) !![(b - a).1, (c - a).1; (b - a).2, (c - a).2]
  have hsub : (fun x => -a + x) ⁻¹' (L '' wpvUnit) ⊆ wpvTri a b c := by
    rintro p ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, hp⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    simp only [L, Matrix.toLin_finTwoProd_apply, Prod.fst_sub, Prod.snd_sub] at hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> linarith
  have hdet : LinearMap.det L = wulffPolyCross (b - a) (c - a) := by
    simp only [L, LinearMap.det_toLin, Matrix.det_fin_two_of, wulffPolyCross]; ring
  calc ENNReal.ofReal (|wulffPolyCross (b - a) (c - a)| / 2)
      = ENNReal.ofReal |LinearMap.det L| * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet]; congr 1; ring
    _ ≤ ENNReal.ofReal |LinearMap.det L| * MeasureTheory.volume wpvUnit := by
        gcongr; exact wpe_unit_ge
    _ = MeasureTheory.volume (L '' wpvUnit) := by
        rw [MeasureTheory.Measure.addHaar_image_linearMap]
    _ = MeasureTheory.volume ((fun x => -a + x) ⁻¹' (L '' wpvUnit)) :=
        (MeasureTheory.measure_preimage_add _ _ _).symm
    _ ≤ _ := MeasureTheory.measure_mono hsub

/-- Two triangles `(w, v₁, v₂)` and `(w, v₂, v₃)` on opposite sides of the line `w v₂`, both inside
`S`: the measure of `S` is at least the sum of their areas. -/
theorem wpe_two_tri (S : Set (ℝ × ℝ)) (w v₁ v₂ v₃ : ℝ × ℝ) (h₁ : wpvTri w v₁ v₂ ⊆ S)
    (h₂ : wpvTri w v₂ v₃ ⊆ S) (hs₁ : wulffPolyCross (v₂ - w) (v₁ - w) ≤ 0)
    (hs₂ : 0 ≤ wulffPolyCross (v₂ - w) (v₃ - w)) :
    ENNReal.ofReal (|wulffPolyCross (v₁ - w) (v₂ - w)| / 2) +
      ENNReal.ofReal (|wulffPolyCross (v₂ - w) (v₃ - w)| / 2) ≤ MeasureTheory.volume S := by
  by_cases hu : v₂ - w = 0
  · have e1 : wulffPolyCross (v₁ - w) (v₂ - w) = 0 := by
      rw [hu]; simp [wulffPolyCross]
    have e2 : wulffPolyCross (v₂ - w) (v₃ - w) = 0 := by
      rw [hu]; simp [wulffPolyCross]
    simp [e1, e2]
  set H : Set (ℝ × ℝ) := {p | wulffPolyCross (v₂ - w) (p - w) < 0} with hH
  have hHm : MeasurableSet H := by
    simp only [hH, wulffPolyCross, Prod.fst_sub, Prod.snd_sub]
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hline := wpv_line_null w (v₂ - w) hu
  have hc : ∀ (s t : ℝ) (x y : ℝ × ℝ), wulffPolyCross (v₂ - w) (s • x + t • y) =
      s * wulffPolyCross (v₂ - w) x + t * wulffPolyCross (v₂ - w) y := by
    intro s t x y
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have hself : wulffPolyCross (v₂ - w) (v₂ - w) = 0 := by simp only [wulffPolyCross]; ring
  have k1 : wpvTri w v₁ v₂ ⊆ (S ∩ H) ∪ {p | wulffPolyCross (v₂ - w) (p - w) = 0} := by
    intro p hp
    obtain ⟨s, t, hs, -, -, hpe⟩ := id hp
    have hv : wulffPolyCross (v₂ - w) (p - w) ≤ 0 := by
      rw [hpe, hc, hself, mul_zero, add_zero]; exact mul_nonpos_of_nonneg_of_nonpos hs hs₁
    rcases hv.lt_or_eq with h | h
    · exact Or.inl ⟨h₁ hp, h⟩
    · exact Or.inr h
  have k2 : wpvTri w v₂ v₃ ⊆ S \ H := by
    intro p hp
    obtain ⟨s, t, -, ht, -, hpe⟩ := id hp
    refine ⟨h₂ hp, ?_⟩
    show ¬ wulffPolyCross (v₂ - w) (p - w) < 0
    rw [hpe, hc, hself, mul_zero, zero_add]
    exact not_lt.mpr (mul_nonneg ht hs₂)
  have e1 : MeasureTheory.volume (wpvTri w v₁ v₂) ≤ MeasureTheory.volume (S ∩ H) := by
    calc MeasureTheory.volume (wpvTri w v₁ v₂)
        ≤ MeasureTheory.volume ((S ∩ H) ∪ {p | wulffPolyCross (v₂ - w) (p - w) = 0}) :=
          MeasureTheory.measure_mono k1
      _ ≤ MeasureTheory.volume (S ∩ H) +
          MeasureTheory.volume {p : ℝ × ℝ | wulffPolyCross (v₂ - w) (p - w) = 0} :=
          MeasureTheory.measure_union_le _ _
      _ = _ := by rw [hline, add_zero]
  have e2 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) k2
  rw [← MeasureTheory.measure_inter_add_sdiff S hHm]
  exact add_le_add ((wpe_tri_ge w v₁ v₂).trans e1) ((wpe_tri_ge w v₂ v₃).trans e2)

/-- Barycentric membership with a positive orientation of the triangle. -/
theorem wpe_tri_mem (a v v' p : ℝ × ℝ) (h1 : 0 ≤ wulffPolyCross (v - a) (p - a))
    (h2 : wulffPolyCross (v' - a) (p - a) ≤ 0) (hg : 0 ≤ wulffPolyCross (v' - v) (p - v))
    (hDpos : 0 < wulffPolyCross (v - a) (v' - a)) : p ∈ wpvTri a v v' := by
  have hD : wulffPolyCross (v - a) (v' - a) = wulffPolyCross (v - a) (p - a) -
      wulffPolyCross (v' - a) (p - a) + wulffPolyCross (v' - v) (p - v) := by
    simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨-wulffPolyCross (v' - a) (p - a) / wulffPolyCross (v - a) (v' - a),
    wulffPolyCross (v - a) (p - a) / wulffPolyCross (v - a) (v' - a),
    div_nonneg (by linarith) hDpos.le, div_nonneg h1 hDpos.le, ?_, ?_⟩
  · rw [← add_div, div_le_one hDpos]; linarith
  · have hne := hDpos.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring

/-! ### Half-plane conditions along a concatenated edge list -/

theorem wpe_half_cons (p v : ℝ × ℝ) (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wpvHalf p v (t :: T) ↔
      wulffPolyCross p (wulffPolyDir t.1) ≤ wulffPolyCross v (wulffPolyDir t.1) ∧
        wpvHalf p (v + t.2.2 • wulffPolyDir t.1) T := by
  constructor
  · intro h
    refine ⟨?_, wpv_half_tail p v t T h⟩
    simpa [wulffPolyYSum] using h [] T t rfl
  · rintro ⟨h0, h⟩ P Q s hT
    cases P with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      simpa [wulffPolyYSum] using h0
    | cons t' P =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      have := h P Q s hT
      simpa only [wulffPolyYSum, List.map_cons, List.sum_cons, add_assoc] using this

theorem wpe_half_append (p : ℝ × ℝ) : ∀ (P R : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    wpvHalf p v (P ++ R) ↔ wpvHalf p v P ∧ wpvHalf p (v + wulffPolyYSum P) R
  | [], R, v => by
    simp only [List.nil_append, wulffPolyYSum, List.map_nil, List.sum_nil, add_zero]
    exact ⟨fun h => ⟨fun P Q t hT => by simp at hT, h⟩, fun h => h.2⟩
  | t :: P, R, v => by
    rw [List.cons_append, wpe_half_cons, wpe_half_cons, wpe_half_append p P R]
    simp only [wulffPolyYSum, List.map_cons, List.sum_cons, add_assoc]
    tauto

/-- Points of a triangle whose vertices satisfy every half-plane condition satisfy them too. -/
theorem wpe_tri_half (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (a b c : ℝ × ℝ)
    (ha : wpvHalf a w T) (hb : wpvHalf b w T) (hc : wpvHalf c w T) :
    ∀ p ∈ wpvTri a b c, wpvHalf p w T := by
  rintro p ⟨s, t, hs, ht, hst, hp⟩ P Q e hT
  have h1 := ha P Q e hT
  have h2 := hb P Q e hT
  have h3 := hc P Q e hT
  have hp' : p = a + s • (b - a) + t • (c - a) := by rw [add_assoc, ← hp]; abel
  have key : wulffPolyCross p (wulffPolyDir e.1) =
      (1 - s - t) * wulffPolyCross a (wulffPolyDir e.1) + s * wulffPolyCross b (wulffPolyDir e.1) +
        t * wulffPolyCross c (wulffPolyDir e.1) := by
    rw [hp']
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - s - t),
    mul_le_mul_of_nonneg_left h2 hs, mul_le_mul_of_nonneg_left h3 ht]

/-! ### Cutting a corner -/

theorem wpe_dir_between {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c - a < π) :
    ∃ α β : ℝ, cos b = α * cos a + β * cos c ∧ sin b = α * sin a + β * sin c ∧
      0 < α ∧ 0 < β ∧ 0 < sin (c - a) := by
  have hs : 0 < sin (c - a) := sin_pos_of_pos_of_lt_pi (by linarith) hca
  have h1 : 0 < sin (c - b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have kc : sin (c - b) * cos a + sin (b - a) * cos c = cos b * sin (c - a) := by
    simp only [sin_sub]; ring
  have ks : sin (c - b) * sin a + sin (b - a) * sin c = sin b * sin (c - a) := by
    simp only [sin_sub]; ring
  refine ⟨sin (c - b) / sin (c - a), sin (b - a) / sin (c - a), ?_, ?_, div_pos h1 hs,
    div_pos h2 hs, hs⟩
  · rw [show sin (c - b) / sin (c - a) * cos a + sin (b - a) / sin (c - a) * cos c =
        (sin (c - b) * cos a + sin (b - a) * cos c) / sin (c - a) by ring, kc,
      mul_div_assoc, div_self hs.ne', mul_one]
  · rw [show sin (c - b) / sin (c - a) * sin a + sin (b - a) / sin (c - a) * sin c =
        (sin (c - b) * sin a + sin (b - a) * sin c) / sin (c - a) by ring, ks,
      mul_div_assoc, div_self hs.ne', mul_one]

/-- Corner cut, covering form: a point in every half-plane of the cut polygon is in every
half-plane of the original polygon or in the corner triangle `(C, v_c, v_b)`. -/
theorem wpe_cut_cover (p w : ℝ × ℝ) (pre post : List (ℝ × ℝ × ℝ))
    (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c)
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < sin (c - a)) (hyb : 0 ≤ yb)
    (hp : wpvHalf p w
      (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) :
    wpvHalf p w (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) ∨
      p ∈ wpvTri (w + wulffPolyYSum pre + (ya + α * yb) • wulffPolyDir a)
        (w + wulffPolyYSum pre + ya • wulffPolyDir a + yb • wulffPolyDir b)
        (w + wulffPolyYSum pre + ya • wulffPolyDir a) := by
  rw [wpe_half_append, wpe_half_cons, wpe_half_cons] at hp
  rw [wpe_half_append, wpe_half_cons, wpe_half_cons, wpe_half_cons]
  dsimp only at hp ⊢
  obtain ⟨hpre, ha, hc, hpost⟩ := hp
  set V := w + wulffPolyYSum pre with hV
  have hdb : wulffPolyDir b = α • wulffPolyDir a + β • wulffPolyDir c := by
    ext <;> simp [wulffPolyDir, hcos, hsin]
  by_cases hbp : wulffPolyCross p (wulffPolyDir b) ≤
      wulffPolyCross (V + ya • wulffPolyDir a) (wulffPolyDir b)
  · left
    refine ⟨hpre, ha, hbp, ?_, ?_⟩
    · refine hc.trans (le_of_eq ?_)
      rw [hdb]
      simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    · have e : V + ya • wulffPolyDir a + yb • wulffPolyDir b + yc • wulffPolyDir c =
          V + (ya + α * yb) • wulffPolyDir a + (yc + β * yb) • wulffPolyDir c := by
        rw [hdb]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      rw [e]; exact hpost
  · right
    rw [not_le] at hbp
    -- the three barycentric numbers
    set A := wulffPolyCross V (wulffPolyDir a) - wulffPolyCross p (wulffPolyDir a) with hA
    set Cc := wulffPolyCross (V + (ya + α * yb) • wulffPolyDir a) (wulffPolyDir c) -
      wulffPolyCross p (wulffPolyDir c) with hCc
    set B := wulffPolyCross p (wulffPolyDir b) -
      wulffPolyCross (V + ya • wulffPolyDir a) (wulffPolyDir b) with hB
    have hA0 : 0 ≤ A := by rw [hA]; linarith
    have hC0 : 0 ≤ Cc := by rw [hCc]; linarith
    have hB0 : 0 < B := by rw [hB]; linarith
    -- `B ≤ α β yb sin(c − a)` forces `yb > 0`
    have hBle : B = -(α * A) - β * Cc + α * β * yb * sin (c - a) := by
      rw [hB, hA, hCc, hdb, sin_sub]
      simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    have hyb' : 0 < yb := by
      rcases hyb.lt_or_eq with h | h
      · exact h
      · rw [← h] at hBle; nlinarith [mul_nonneg hα.le hA0, mul_nonneg hβ.le hC0]
    apply wpe_tri_mem
    · have : wulffPolyCross (V + ya • wulffPolyDir a + yb • wulffPolyDir b -
          (V + (ya + α * yb) • wulffPolyDir a)) (p - (V + (ya + α * yb) • wulffPolyDir a)) =
          β * yb * Cc := by
        rw [hCc, hdb]
        simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this]; exact mul_nonneg (mul_nonneg hβ.le hyb) hC0
    · have : wulffPolyCross (V + ya • wulffPolyDir a - (V + (ya + α * yb) • wulffPolyDir a))
          (p - (V + (ya + α * yb) • wulffPolyDir a)) = -(α * yb * A) := by
        rw [hA]
        simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this]; nlinarith [mul_nonneg (mul_nonneg hα.le hyb) hA0]
    · have : wulffPolyCross (V + ya • wulffPolyDir a -
          (V + ya • wulffPolyDir a + yb • wulffPolyDir b))
          (p - (V + ya • wulffPolyDir a + yb • wulffPolyDir b)) = yb * B := by
        rw [hB]
        simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this]; exact mul_nonneg hyb hB0.le
    · have : wulffPolyCross (V + ya • wulffPolyDir a + yb • wulffPolyDir b -
          (V + (ya + α * yb) • wulffPolyDir a))
          (V + ya • wulffPolyDir a - (V + (ya + α * yb) • wulffPolyDir a)) =
          α * β * yb * yb * sin (c - a) := by
        rw [hdb, sin_sub]
        simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this]; exact mul_pos (mul_pos (mul_pos (mul_pos hα hβ) hyb') hyb') hs

/-- Corner cut, measure form: the cut polygon has measure at most that of the original polygon
plus the area `αβ sin(c − a) y_b² / 2` of the corner triangle. -/
theorem wpe_cut_vol (w : ℝ × ℝ) (pre post : List (ℝ × ℝ × ℝ))
    (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c)
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < sin (c - a)) (hyb : 0 ≤ yb) :
    MeasureTheory.volume (wulffPolyHalfPlanes w
        (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) ≤
      MeasureTheory.volume (wulffPolyHalfPlanes w
        (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)) +
        ENNReal.ofReal (α * β * sin (c - a) * yb * yb / 2) := by
  have hdb : wulffPolyDir b = α • wulffPolyDir a + β • wulffPolyDir c := by
    ext <;> simp [wulffPolyDir, hcos, hsin]
  set V := w + wulffPolyYSum pre with hV
  have hx : wulffPolyCross (V + ya • wulffPolyDir a + yb • wulffPolyDir b -
      (V + (ya + α * yb) • wulffPolyDir a))
      (V + ya • wulffPolyDir a - (V + (ya + α * yb) • wulffPolyDir a)) =
      α * β * sin (c - a) * yb * yb := by
    rw [hdb, sin_sub]
    simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hδ : 0 ≤ α * β * sin (c - a) * yb * yb :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα.le hβ.le) hs.le) hyb) hyb
  calc MeasureTheory.volume (wulffPolyHalfPlanes w
        (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post))
      ≤ MeasureTheory.volume (wulffPolyHalfPlanes w
          (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) ∪
          wpvTri (V + (ya + α * yb) • wulffPolyDir a)
            (V + ya • wulffPolyDir a + yb • wulffPolyDir b) (V + ya • wulffPolyDir a)) :=
        MeasureTheory.measure_mono fun p hp =>
          wpe_cut_cover p w pre post a b c xa ya xb yb xc yc α β hcos hsin hα hβ hs hyb hp
    _ ≤ _ := MeasureTheory.measure_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (wpv_tri_vol _ _ _).trans (le_of_eq ?_)
        rw [hx, abs_of_nonneg hδ]

theorem wpe_cut_nonneg (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hy : ∀ t ∈ pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post, 0 ≤ t.2.2) :
    ∀ t ∈ pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post,
      0 ≤ t.2.2 := by
  intro t ht
  have hA : 0 ≤ ya := hy (a, xa, ya) (by simp)
  have hB : 0 ≤ yb := hy (b, xb, yb) (by simp)
  have hC : 0 ≤ yc := hy (c, xc, yc) (by simp)
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | rfl | ht
  · exact hy t (by simp [ht])
  · show 0 ≤ ya + α * yb; nlinarith [mul_nonneg hα hB]
  · show 0 ≤ yc + β * yb; nlinarith [mul_nonneg hβ hB]
  · exact hy t (by simp [ht])

/-- One induction step: cutting the corner `b` reduces the lower bound to the cut polygon. -/
theorem wpe_step (w : ℝ × ℝ) (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc : ℝ)
    (hab : a < b) (hbc : b < c) (hca : c - a < π) (hyb : 0 ≤ yb)
    (ih : ∀ α β : ℝ, cos b = α * cos a + β * cos c → sin b = α * sin a + β * sin c →
      0 < α → 0 < β →
      ENNReal.ofReal (wulffPolyMixed (wulffPolyDiagY
          (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) / 2) ≤
        MeasureTheory.volume (wulffPolyHalfPlanes w
          (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post))) :
    ENNReal.ofReal (wulffPolyMixed (wulffPolyDiagY
        (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)) / 2) ≤
      MeasureTheory.volume (wulffPolyHalfPlanes w
        (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)) := by
  obtain ⟨α, β, hcos, hsin, hα, hβ, hs⟩ := wpe_dir_between hab hbc hca
  have hm := mixed_cut (wulffPolyDiagY pre) (wulffPolyDiagY post) a b c ya ya yb yb yc yc α β
    hcos hsin
  have e1 : wulffPolyDiagY (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) =
      wulffPolyDiagY pre ++ (a, ya, ya) :: (b, yb, yb) :: (c, yc, yc) :: wulffPolyDiagY post := by
    simp [wulffPolyDiagY]
  have e2 : wulffPolyDiagY
      (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post) =
      wulffPolyDiagY pre ++ (a, ya + α * yb, ya + α * yb) :: (c, yc + β * yb, yc + β * yb) ::
        wulffPolyDiagY post := by
    simp [wulffPolyDiagY]
  have h1 := ih α β hcos hsin hα hβ
  rw [e2, ← hm] at h1
  rw [e1]
  set Q := wulffPolyMixed
    (wulffPolyDiagY pre ++ (a, ya, ya) :: (b, yb, yb) :: (c, yc, yc) :: wulffPolyDiagY post)
  have hδ : 0 ≤ α * β * sin (c - a) * yb * yb :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα.le hβ.le) hs.le) hyb) hyb
  by_cases hQ : Q ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact bot_le
  have h2 := wpe_cut_vol w pre post a b c xa ya xb yb xc yc α β hcos hsin hα hβ hs hyb
  rw [show (Q + α * β * sin (c - a) * yb * yb) / 2 = Q / 2 + α * β * sin (c - a) * yb * yb / 2
    by ring, ENNReal.ofReal_add (by linarith) (by linarith)] at h1
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (h1.trans h2)

/-- Base cases: two triangles of the fan from `w`. -/
theorem wpe_base (S : Set (ℝ × ℝ)) (Q : ℝ) (w v₁ v₂ v₃ : ℝ × ℝ) (h₁ : wpvTri w v₁ v₂ ⊆ S)
    (h₂ : wpvTri w v₂ v₃ ⊆ S) (hs₁ : wulffPolyCross (v₂ - w) (v₁ - w) ≤ 0)
    (hs₂ : 0 ≤ wulffPolyCross (v₂ - w) (v₃ - w))
    (hQ : Q = wulffPolyCross (v₁ - w) (v₂ - w) + wulffPolyCross (v₂ - w) (v₃ - w)) :
    ENNReal.ofReal (Q / 2) ≤ MeasureTheory.volume S := by
  refine le_trans ?_ (wpe_two_tri S w v₁ v₂ v₃ h₁ h₂ hs₁ hs₂)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hQ]
  linarith [le_abs_self (wulffPolyCross (v₁ - w) (v₂ - w)),
    le_abs_self (wulffPolyCross (v₂ - w) (v₃ - w))]

/-- Lower bound: an admissible convex closed polygon has Lebesgue measure at least `Q(y)/2`. -/
theorem wpe_vol_ge : ∀ (n : ℕ) (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ), T.length ≤ n →
    WulffPolyAngles (T.map Prod.fst) → (∀ t ∈ T, 0 ≤ t.2.2) → wulffPolyYSum T = 0 →
    ENNReal.ofReal (wulffPolyMixed (wulffPolyDiagY T) / 2) ≤
      MeasureTheory.volume (wulffPolyHalfPlanes w T) := by
  intro n
  induction n with
  | zero =>
    intro T w hlen hA _ _
    rcases T with _ | ⟨t, T⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp at hlen
  | succ n ih =>
    intro T w hlen hA hy hY
    have hV : ∀ u ∈ wulffPolyVerts w T, wpvHalf u w T := fun u hu => by
      have : u ∈ wulffPolyHalfPlanes w T := by
        rw [wulff_halfplanes_eq_convexHull w T hA hy hY]; exact subset_convexHull ℝ _ hu
      exact this
    have hsub : ∀ a b c, a ∈ wulffPolyVerts w T → b ∈ wulffPolyVerts w T →
        c ∈ wulffPolyVerts w T → wpvTri a b c ⊆ wulffPolyHalfPlanes w T :=
      fun a b c ha hb hc => wpe_tri_half w T a b c (hV a ha) (hV b hb) (hV c hc)
    have hY1 := congrArg Prod.fst hY
    have hY2 := congrArg Prod.snd hY
    rcases T with _ | ⟨⟨a0, x0, y0⟩, _ | ⟨⟨a1, x1, y1⟩, _ | ⟨⟨a2, x2, y2⟩, _ | ⟨⟨a3, x3, y3⟩,
      _ | ⟨⟨a4, x4, y4⟩, rest⟩⟩⟩⟩⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, wulffPolyLast] at hA
      linarith [hA.2.1, pi_pos]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      linarith [hA.1.1.2, hA.2.1]
    · -- triangle
      simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, -, -⟩, -, -⟩ := hA
      have hy0 : 0 ≤ y0 := hy (a0, x0, y0) (by simp)
      have hy1 : 0 ≤ y1 := hy (a1, x1, y1) (by simp)
      simp only [wulffPolyYSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero, add_zero] at hY1 hY2
      refine wpe_base _ _ w (w + y0 • wulffPolyDir a0)
        (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1) w
        (hsub _ _ _ (by simp [wulffPolyVerts]) (by simp [wulffPolyVerts])
          (by simp [wulffPolyVerts]))
        (hsub _ _ _ (by simp [wulffPolyVerts]) (by simp [wulffPolyVerts])
          (by simp [wulffPolyVerts])) ?_ ?_ ?_
      · have e : wulffPolyCross (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1 - w)
            (w + y0 • wulffPolyDir a0 - w) = -(y0 * y1 * sin (a1 - a0)) := by
          rw [sin_sub]
          simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [e]
        have := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ a1 - a0) (by linarith)
        nlinarith [mul_nonneg (mul_nonneg hy0 hy1) this]
      · simp [wulffPolyCross]
      · simp only [wulffPolyDiagY, List.map_cons, List.map_nil, mixed_cons, mixed_nil, ysum_cons,
          ysum_nil, wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
          sub_self]
        linear_combination (y2 * sin a2) * hY1 - (y2 * cos a2) * hY2
    · -- quadrilateral
      simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, -, ⟨h23, g23⟩, -⟩, -, -⟩ := hA
      have hy0 : 0 ≤ y0 := hy (a0, x0, y0) (by simp)
      have hy1 : 0 ≤ y1 := hy (a1, x1, y1) (by simp)
      have hy2 : 0 ≤ y2 := hy (a2, x2, y2) (by simp)
      have hy3 : 0 ≤ y3 := hy (a3, x3, y3) (by simp)
      simp only [wulffPolyYSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero, add_zero] at hY1 hY2
      refine wpe_base _ _ w (w + y0 • wulffPolyDir a0)
        (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1)
        (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1 + y2 • wulffPolyDir a2)
        (hsub _ _ _ (by simp [wulffPolyVerts]) (by simp [wulffPolyVerts])
          (by simp [wulffPolyVerts]))
        (hsub _ _ _ (by simp [wulffPolyVerts]) (by simp [wulffPolyVerts])
          (by simp [wulffPolyVerts])) ?_ ?_ ?_
      · have e : wulffPolyCross (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1 - w)
            (w + y0 • wulffPolyDir a0 - w) = -(y0 * y1 * sin (a1 - a0)) := by
          rw [sin_sub]
          simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [e]
        have := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ a1 - a0) (by linarith)
        nlinarith [mul_nonneg (mul_nonneg hy0 hy1) this]
      · have e : wulffPolyCross (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1 - w)
            (w + y0 • wulffPolyDir a0 + y1 • wulffPolyDir a1 + y2 • wulffPolyDir a2 - w) =
            y2 * y3 * sin (a3 - a2) := by
          rw [sin_sub]
          simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination (y2 * sin a2) * hY1 - (y2 * cos a2) * hY2
        rw [e]
        exact mul_nonneg (mul_nonneg hy2 hy3)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · simp only [wulffPolyDiagY, List.map_cons, List.map_nil, mixed_cons, mixed_nil, ysum_cons,
          ysum_nil, wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
        linear_combination (y3 * sin a3) * hY1 - (y3 * cos a3) * hY2
    · -- five or more edges: cut corner 1 or corner 3
      have hy' := hy
      simp only [List.map_cons, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩ := hA
      have hlast := gaps_le_last (rest.map Prod.fst) a4 hrest
      by_cases c1 : a2 - a0 < π
      · refine wpe_step w [] ((a3, x3, y3) :: (a4, x4, y4) :: rest) a0 a1 a2 x0 y0 x1 y1 x2 y2
          (by linarith) h12 c1 (hy (a1, x1, y1) (by simp)) ?_
        intro α β hcos hsin hα hβ
        refine ih _ w ?_ ?_ ?_ ?_
        · simp only [List.length_cons, List.nil_append] at hlen ⊢; omega
        · simp only [List.nil_append, List.map_cons, WulffPolyAngles, WulffPolyGaps,
            wulffPolyLast]
          exact ⟨⟨⟨by linarith, c1⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩
        · exact wpe_cut_nonneg [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hα.le hβ.le hy'
        · exact (ysum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hY
      by_cases c3 : a4 - a2 < π
      · refine wpe_step w [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4
          h23 h34 c3 (hy (a3, x3, y3) (by simp)) ?_
        intro α β hcos hsin hα hβ
        refine ih _ w ?_ ?_ ?_ ?_
        · simp only [List.length_cons, List.nil_append, List.cons_append] at hlen ⊢; omega
        · simp only [List.cons_append, List.nil_append, List.map_cons, WulffPolyAngles,
            WulffPolyGaps, wulffPolyLast]
          exact ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨by linarith, c3⟩, hrest⟩, s1, s2⟩
        · exact wpe_cut_nonneg [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4 α β
            hα.le hβ.le hy'
        · exact (ysum_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4 α β hcos
            hsin).symm.trans hY
      exfalso
      linarith

/-! ### Exact area -/

theorem wpe_shoelace_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (hY : wulffPolyYSum T = 0) :
    wulffPolyShoelace w (wulffPolyEdgesY T) = wulffPolyMixed (wulffPolyDiagY T) := by
  rw [edgesY_eq, wulffPolyShoelace_eq_mixed w _ (by rw [xsum_diagY]; exact hY), diagX_diagY]

/-- **Lebesgue area of an admissible convex polygon.** The convex hull of the vertices of an
admissible convex closed polygon with `yᵢ ≥ 0` and positive shoelace sum has Lebesgue measure equal
to half the shoelace sum. -/
theorem wulff_polygon_volume_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T)) :
    MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) =
      ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) := by
  refine le_antisymm (wulff_polygon_volume_le w T hA hy hY hpos) ?_
  rw [wpe_shoelace_eq w T hY, ← wulff_halfplanes_eq_convexHull w T hA hy hY]
  exact wpe_vol_ge T.length T w le_rfl hA hy hY

/-! ### Energy of a dilate and the converse -/

theorem wpe_zip (k : ℝ) : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    (List.zipWith (· * ·) (wulffPolySupport w T) (T.map fun t => k * t.2.2)).sum =
      k * wulffPolyEnergy w (wulffPolyDiagY T)
  | w, [] => by simp [wulffPolyEnergy, wulffPolySupport, wulffPolyDiagY]
  | w, t :: T => by
    have ih := wpe_zip k (w + t.2.2 • wulffPolyDir t.1) T
    simp only [wulffPolyEnergy, wulffPolyDiagY, wulffPolySupport, List.map_cons,
      List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

/-- Energy of a walk whose per-direction lengths are `k` times the edge lengths of `W`. -/
theorem wpe_energy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)) (k : ℝ)
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) :
    wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) L =
      k * wulffPolyShoelace w (wulffPolyEdgesY T) := by
  rw [← wulff_halfplanes_eq_convexHull w T hA hy hY, wulff_walk_set_energy_eq w T hA hy hY,
    wulff_walk_cryst_energy_facet w T hA hy hY L hdir, wpe_shoelace_eq w T hY,
    ← wulffPolyEnergy_eq_mixed w (wulffPolyDiagY T) (by rw [xsum_diagY]; exact hY)
      (by rw [ysum_diagY]; exact hY)]
  unfold wulffWalkEnergy
  rw [List.map_congr_left hlen]
  exact wpe_zip k w T

/-- **Converse of the equality case.** If `W` is an admissible convex polygon (convex hull of its
vertices) and the closed walk `L` has its edges in the facet directions of `W`, per-direction lengths
`k yᵢ`, and the area of its convex rearrangement `k² A(W)`, then equality holds in the
Lebesgue-area Wulff inequality. -/
theorem wulff_polygon_volume_energy_eq_of_dilate (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℝ)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2)
    (hSk : wulffPolyShoelace v (wulffWalkEdges L) =
      k ^ 2 * wulffPolyShoelace w (wulffPolyEdgesY T)) :
    wulffPolyShoelace v (wulffWalkEdges L) *
        (2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) =
      wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) L ^ 2 := by
  rw [wpe_energy w T L k hA hy hY hdir hlen, wulff_polygon_volume_eq w T hA hy hY hpos,
    ENNReal.toReal_ofReal (by linarith), hSk]
  ring

/-- **Equality case of the Wulff inequality with Lebesgue area, as an equivalence.** For compact
`W` with `0` in its interior and a closed walk `L` with nonnegative lengths and positive shoelace
sum, `(2A(L)) · (2|W|) = E_W(L)²` holds if and only if `W` is the convex hull of the vertices of an
admissible convex closed polygon whose facet directions contain those of `L`, the per-direction
lengths of `L` are `k > 0` times the edge lengths of `W`, and `2A(L) = k² · 2A(W)` (the walk has
the area of its convex rearrangement `k W`). -/
theorem wulff_body_volume_energy_eq_iff (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L)) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
        wulffWalkSetEnergy W L ^ 2 ↔
      ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ), WulffPolyAngles (T.map Prod.fst) ∧
        (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧
        0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
        W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
        (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
        0 < k ∧ (∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) ∧
        wulffPolyShoelace v (wulffWalkEdges L) =
          k ^ 2 * wulffPolyShoelace w (wulffPolyEdgesY T) := by
  constructor
  · intro hEq
    obtain ⟨w, T, k, hA, hy, hY, hpos, hW, hvol, hdir, hk, hlen⟩ :=
      wulff_body_volume_energy_eq W hWc h0 v L hL hclosed hS hEq
    refine ⟨w, T, k, hA, hy, hY, hpos, hW, hdir, hk, hlen, ?_⟩
    have hE := wpe_energy w T L k hA hy hY hdir hlen
    rw [← hW] at hE
    rw [hE, hvol] at hEq
    have h2 : wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T) =
        k ^ 2 * wulffPolyShoelace w (wulffPolyEdgesY T) *
          wulffPolyShoelace w (wulffPolyEdgesY T) := by
      linear_combination hEq
    exact mul_right_cancel₀ hpos.ne' h2
  · rintro ⟨w, T, k, hA, hy, hY, hpos, rfl, hdir, -, hlen, hSk⟩
    exact wulff_polygon_volume_energy_eq_of_dilate w T hA hy hY hpos v L k hdir hlen hSk

end Coelestis.Surface
