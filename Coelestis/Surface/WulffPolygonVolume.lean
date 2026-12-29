import Coelestis.Surface.WulffConvexBody
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# SF-09 · Lebesgue area of a convex polygon and the Lebesgue-area Wulff inequality

**Theory.** Planar Wulff inequality with a general Wulff shape `W` (as in `Surface.WulffConvexBody`),
now with the Lebesgue measure of `W` as its area. The missing input of round 7 is a fact about
polygons only: an admissible convex closed polygon (facet angles as in `WulffPolyAngles`, edge
lengths `yᵢ ≥ 0`, `∑ yᵢdᵢ = 0`, positive shoelace sum) has Lebesgue measure, taken on the convex hull
of its vertices, at most half its shoelace sum.

**Results.**
* `wulff_polygon_volume_le`: `volume (convexHull {vertices}) ≤ shoelace/2` for every admissible
  convex closed polygon of positive area (the hypothesis `hPoly` of
  `wulff_body_volume_energy_sq_of_polygon_area`).
* `wulff_body_volume_energy_sq`: for bounded `W` with `0 ∈ interior W` and every closed polygonal
  walk `L` with `ℓₖ ≥ 0`, `(2A(L)) · (2 · |W|) ≤ E_W(L)²`, where `|W| = (volume W).toReal`,
  `E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` and `h_W` is the set-supremum support function. That is
  `E_W(L)² ≥ 4 · |W| · A(L)` with Lebesgue measure.

**Assumptions.** As in `Surface.WulffConvexBody`: `W` bounded with `0 ∈ interior W` (compactness,
convexity and measurability of `W` are not used); walk closed, `ℓₖ ≥ 0`.

**Not covered.** Equality `volume (polygon) = shoelace/2` (only `≤` is proved and needed); the
identity `volume W = wulffOuterArea W`; equality case for non-polygonal `W`; curved competitors;
dimension three.

**Proof sketch.** By `wulff_halfplanes_eq_convexHull` the hull is the set of points in every edge
half-plane. Fan from the first vertex `a`: for `p` in the hull, `f(v) = (v − a) × (p − a)` is
`> 0` at the end of the first edge of positive length (unless `p` lies on that edge's line, a
null set) and `0` at the last vertex `a`; at the last vertex `vₖ` with `f(vₖ) > 0`,
`f(vₖ₊₁) ≤ 0`, and the edge half-plane gives `(vₖ₊₁ − vₖ) × (p − vₖ) ≥ 0`; these three numbers are
the (unnormalised) barycentric coordinates of `p` in the triangle `(a, vₖ, vₖ₊₁)`, whose cross
product is their sum, hence positive. A triangle is the image of the unit triangle under a linear
map of determinant `(b − a) × (c − a)` (`addHaar_image_linearMap`); the unit triangle lies in
`regionBetween (−ε) (1 − s + ε)` over `[0, 1]`, of area `1/2 + 2ε`. Each fan cross product is
`yₖ (⟨vₖ, nₖ⟩ − ⟨a, nₖ⟩) ≥ 0`, and their sum is the shoelace sum minus `a × ∑ yᵢdᵢ = 0`.

Catalogue: SF-09 (unnumbered `wulff_polygon_volume_le`, SF-09.12; helpers `wpv_*` unnumbered).
-/

set_option autoImplicit false

open Real MeasureTheory

namespace Coelestis.Surface

/-! ### Triangles and the fan from the first vertex (proof-only helpers) -/

/-- Closed triangle `{a + s(b − a) + t(c − a) : s, t ≥ 0, s + t ≤ 1}`. -/
def wpvTri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p - a = s • (b - a) + t • (c - a)}

/-- Fan of triangles `(a, vₖ, vₖ₊₁)` along the polygon with first vertex `v` and edge list `T`. -/
noncomputable def wpvFan (a : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → Set (ℝ × ℝ)
  | _, [] => ∅
  | v, t :: T => wpvTri a v (v + t.2.2 • wulffPolyDir t.1) ∪
      wpvFan a (v + t.2.2 • wulffPolyDir t.1) T

/-- Sum of the fan cross products `∑ₖ (vₖ − a) × (vₖ₊₁ − a)`. -/
noncomputable def wpvFanSum (a : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → ℝ
  | _, [] => 0
  | v, t :: T => wulffPolyCross (v - a) (v + t.2.2 • wulffPolyDir t.1 - a) +
      wpvFanSum a (v + t.2.2 • wulffPolyDir t.1) T

/-- `p` lies in every edge half-plane `⟨p, nᵢ⟩ ≤ γᵢ` of the polygon with first vertex `v`
(same form as `wulffPolyHalfPlanes`). -/
def wpvHalf (p v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : Prop :=
  ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q →
    wulffPolyCross p (wulffPolyDir t.1) ≤ wulffPolyCross (v + wulffPolyYSum P) (wulffPolyDir t.1)

/-- The closed unit triangle `{(s, t) : s, t ≥ 0, s + t ≤ 1}`. -/
def wpvUnit : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-! ### Measure of a triangle and of a line -/

theorem wpv_unit_eps (ε : ℝ) (hε : 0 < ε) :
    MeasureTheory.volume wpvUnit ≤ ENNReal.ofReal (1 / 2 + 2 * ε) := by
  have hsub : wpvUnit ⊆ regionBetween (fun _ : ℝ => -ε) (fun s => 1 - s + ε) (Set.Icc 0 1) := by
    rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
    exact ⟨⟨hs, by linarith⟩, by show -ε < t; linarith, by show t < 1 - s + ε; linarith⟩
  calc MeasureTheory.volume wpvUnit
      ≤ MeasureTheory.volume (regionBetween (fun _ : ℝ => -ε) (fun s => 1 - s + ε) (Set.Icc 0 1)) :=
        MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal (1 / 2 + 2 * ε) := by
      rw [MeasureTheory.Measure.volume_eq_prod, volume_regionBetween_eq_integral
        continuous_const.integrableOn_Icc
        ((by fun_prop : Continuous fun s : ℝ => 1 - s + ε).integrableOn_Icc) measurableSet_Icc
        (fun x hx => by linarith [hx.2])]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hf : ((fun s : ℝ => 1 - s + ε) - fun _ : ℝ => -ε : ℝ → ℝ) = fun y => (1 + 2 * ε) - y := by
        funext y; simp only [Pi.sub_apply]; ring
      rw [hf]
      show ∫ x in (0 : ℝ)..1, (1 + 2 * ε - x) = _
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        (continuous_id'.intervalIntegrable 0 1), integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring

theorem wpv_unit : MeasureTheory.volume wpvUnit ≤ ENNReal.ofReal (1 / 2) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have h := wpv_unit_eps ((ε : ℝ) / 2) (by linarith)
  rw [show (1 : ℝ) / 2 + 2 * ((ε : ℝ) / 2) = 1 / 2 + ε by ring,
    ENNReal.ofReal_add (by norm_num) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h
  exact h

theorem wpv_tri_vol (a b c : ℝ × ℝ) :
    MeasureTheory.volume (wpvTri a b c) ≤
      ENNReal.ofReal (|wulffPolyCross (b - a) (c - a)| / 2) := by
  have : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) !![(b - a).1, (c - a).1; (b - a).2, (c - a).2]
  have hsub : wpvTri a b c ⊆ (fun x => -a + x) ⁻¹' (L '' wpvUnit) := by
    rintro p ⟨s, t, hs, ht, hst, hp⟩
    refine ⟨(s, t), ⟨hs, ht, hst⟩, ?_⟩
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at h1 h2
    simp only [L, Matrix.toLin_finTwoProd_apply, Prod.fst_sub, Prod.snd_sub]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> linarith
  have hdet : LinearMap.det L = wulffPolyCross (b - a) (c - a) := by
    simp only [L, LinearMap.det_toLin, Matrix.det_fin_two_of, wulffPolyCross]; ring
  calc MeasureTheory.volume (wpvTri a b c)
      ≤ MeasureTheory.volume ((fun x => -a + x) ⁻¹' (L '' wpvUnit)) :=
        MeasureTheory.measure_mono hsub
    _ = MeasureTheory.volume (L '' wpvUnit) := MeasureTheory.measure_preimage_add _ _ _
    _ = ENNReal.ofReal |LinearMap.det L| * MeasureTheory.volume wpvUnit := by
        rw [MeasureTheory.Measure.addHaar_image_linearMap]
    _ ≤ ENNReal.ofReal |LinearMap.det L| * ENNReal.ofReal (1 / 2) := by
        gcongr; exact wpv_unit
    _ = _ := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet]
        congr 1; ring

theorem wpv_line_null (a u : ℝ × ℝ) (hu : u ≠ 0) :
    MeasureTheory.volume {p : ℝ × ℝ | wulffPolyCross u (p - a) = 0} = 0 := by
  have : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  let φ : (ℝ × ℝ) →ₗ[ℝ] ℝ := u.1 • LinearMap.snd ℝ ℝ ℝ - u.2 • LinearMap.fst ℝ ℝ ℝ
  have hφ : ∀ x : ℝ × ℝ, φ x = u.1 * x.2 - u.2 * x.1 := fun x => by
    simp [φ]
  have hker : LinearMap.ker φ ≠ ⊤ := by
    intro h
    have hm : ((-u.2, u.1) : ℝ × ℝ) ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hφ] at hm
    apply hu
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have hset : {p : ℝ × ℝ | wulffPolyCross u (p - a) = 0} =
      (fun x => -a + x) ⁻¹' (LinearMap.ker φ : Set (ℝ × ℝ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hφ,
      wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    constructor <;> intro h <;> linarith
  rw [hset, MeasureTheory.measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_submodule _ _ hker

/-! ### Covering the polygon by the fan -/

theorem wpv_half_tail (p v : ℝ × ℝ) (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (h : wpvHalf p v (t :: T)) : wpvHalf p (v + t.2.2 • wulffPolyDir t.1) T := by
  intro P Q s hT
  have := h (t :: P) Q s (by rw [hT]; rfl)
  simpa only [wulffPolyYSum, List.map_cons, List.sum_cons, add_assoc] using this

theorem wpv_half_append (p : ℝ × ℝ) : ∀ (P Q : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    wpvHalf p v (P ++ Q) → wpvHalf p (v + wulffPolyYSum P) Q
  | [], Q, v, h => by simpa [wulffPolyYSum] using h
  | t :: P, Q, v, h => by
    have := wpv_half_append p P Q _ (wpv_half_tail p v t (P ++ Q) h)
    simpa only [wulffPolyYSum, List.map_cons, List.sum_cons, add_assoc] using this

theorem wpv_fan_append (a : ℝ × ℝ) : ∀ (P Q : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    wpvFan a (v + wulffPolyYSum P) Q ⊆ wpvFan a v (P ++ Q)
  | [], Q, v => by simp [wulffPolyYSum]
  | t :: P, Q, v => by
    intro x hx
    have := wpv_fan_append a P Q (v + t.2.2 • wulffPolyDir t.1)
    simp only [List.cons_append, wpvFan, Set.mem_union]
    right
    apply this
    simpa only [wulffPolyYSum, List.map_cons, List.sum_cons, add_assoc] using hx

/-- Barycentric step: `p` is in the triangle `(a, v, v')` when it is strictly left of `a → v`,
weakly right of `a → v'`, and weakly left of the edge `v → v'`. -/
theorem wpv_tri_mem (a v v' p : ℝ × ℝ) (h1 : 0 < wulffPolyCross (v - a) (p - a))
    (h2 : wulffPolyCross (v' - a) (p - a) ≤ 0) (hg : 0 ≤ wulffPolyCross (v' - v) (p - v)) :
    p ∈ wpvTri a v v' := by
  have hD : wulffPolyCross (v - a) (v' - a) = wulffPolyCross (v - a) (p - a) -
      wulffPolyCross (v' - a) (p - a) + wulffPolyCross (v' - v) (p - v) := by
    simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
  have hDpos : 0 < wulffPolyCross (v - a) (v' - a) := by linarith
  refine ⟨-wulffPolyCross (v' - a) (p - a) / wulffPolyCross (v - a) (v' - a),
    wulffPolyCross (v - a) (p - a) / wulffPolyCross (v - a) (v' - a),
    div_nonneg (by linarith) hDpos.le, div_nonneg h1.le hDpos.le, ?_, ?_⟩
  · rw [← add_div, div_le_one hDpos]; linarith
  · have hne := hDpos.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring

theorem wpv_cover (a p : ℝ × ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    (∀ t ∈ T, 0 ≤ t.2.2) → wpvHalf p v T → 0 < wulffPolyCross (v - a) (p - a) →
    wulffPolyCross (v + wulffPolyYSum T - a) (p - a) ≤ 0 → p ∈ wpvFan a v T
  | [], v, _, _, h1, h2 => by
    simp only [wulffPolyYSum, List.map_nil, List.sum_nil, add_zero] at h2
    linarith
  | t :: T, v, hy, hH, h1, h2 => by
    simp only [wpvFan, Set.mem_union]
    by_cases hpos : 0 < wulffPolyCross (v + t.2.2 • wulffPolyDir t.1 - a) (p - a)
    · right
      refine wpv_cover a p T _ (fun s hs => hy s (List.mem_cons_of_mem _ hs))
        (wpv_half_tail p v t T hH) hpos ?_
      simpa only [wulffPolyYSum, List.map_cons, List.sum_cons, add_assoc] using h2
    · left
      refine wpv_tri_mem a v _ p h1 (le_of_not_gt hpos) ?_
      have h0 := hH [] T t rfl
      simp only [wulffPolyYSum, List.map_nil, List.sum_nil, add_zero] at h0
      have he : wulffPolyCross (v + t.2.2 • wulffPolyDir t.1 - v) (p - v) =
          t.2.2 * (wulffPolyCross v (wulffPolyDir t.1) - wulffPolyCross p (wulffPolyDir t.1)) := by
        simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [he]
      exact mul_nonneg (hy t (by simp)) (by linarith)

/-! ### Fan volume and the shoelace sum -/

theorem wpv_fan_vol (a : ℝ × ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    (∀ t ∈ T, 0 ≤ t.2.2) → wpvHalf a v T →
    0 ≤ wpvFanSum a v T ∧
      MeasureTheory.volume (wpvFan a v T) ≤ ENNReal.ofReal (wpvFanSum a v T / 2)
  | [], v, _, _ => by simp [wpvFan, wpvFanSum]
  | t :: T, v, hy, hH => by
    obtain ⟨ih1, ih2⟩ := wpv_fan_vol a T _ (fun s hs => hy s (List.mem_cons_of_mem _ hs))
      (wpv_half_tail a v t T hH)
    have hc : 0 ≤ wulffPolyCross (v - a) (v + t.2.2 • wulffPolyDir t.1 - a) := by
      have h0 := hH [] T t rfl
      simp only [wulffPolyYSum, List.map_nil, List.sum_nil, add_zero] at h0
      have he : wulffPolyCross (v - a) (v + t.2.2 • wulffPolyDir t.1 - a) =
          t.2.2 * (wulffPolyCross v (wulffPolyDir t.1) - wulffPolyCross a (wulffPolyDir t.1)) := by
        simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [he]
      exact mul_nonneg (hy t (by simp)) (by linarith)
    simp only [wpvFan, wpvFanSum]
    refine ⟨by linarith, ?_⟩
    calc MeasureTheory.volume (wpvTri a v (v + t.2.2 • wulffPolyDir t.1) ∪
          wpvFan a (v + t.2.2 • wulffPolyDir t.1) T)
        ≤ MeasureTheory.volume (wpvTri a v (v + t.2.2 • wulffPolyDir t.1)) +
          MeasureTheory.volume (wpvFan a (v + t.2.2 • wulffPolyDir t.1) T) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (|wulffPolyCross (v - a) (v + t.2.2 • wulffPolyDir t.1 - a)| / 2) +
          ENNReal.ofReal (wpvFanSum a (v + t.2.2 • wulffPolyDir t.1) T / 2) :=
          add_le_add (wpv_tri_vol _ _ _) ih2
      _ = _ := by
          rw [abs_of_nonneg hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

theorem wpv_fanSum_eq (a : ℝ × ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ),
    wpvFanSum a v T = wulffPolyShoelace v (wulffPolyEdgesY T) - wulffPolyCross a (wulffPolyYSum T)
  | [], v => by
    simp [wpvFanSum, wulffPolyShoelace, wulffPolyEdgesY, wulffPolyYSum, wulffPolyCross]
  | t :: T, v => by
    have ih := wpv_fanSum_eq a T (v + t.2.2 • wulffPolyDir t.1)
    simp only [wpvFanSum, wulffPolyEdgesY, List.map_cons, wulffPolyShoelace, wulffPolyYSum,
      List.sum_cons] at ih ⊢
    rw [ih]
    simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring

theorem wpv_first_pos : ∀ (T : List (ℝ × ℝ × ℝ)), (∀ t ∈ T, 0 ≤ t.2.2) →
    (∀ t ∈ T, t.2.2 = 0) ∨
      ∃ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q ∧ wulffPolyYSum P = 0 ∧ 0 < t.2.2
  | [], _ => Or.inl (by simp)
  | t :: T, hy => by
    rcases (hy t (by simp)).lt_or_eq with h | h
    · exact Or.inr ⟨[], T, t, rfl, by simp [wulffPolyYSum], h⟩
    · rcases wpv_first_pos T (fun s hs => hy s (List.mem_cons_of_mem _ hs)) with
        h' | ⟨P, Q, s, hT, hP, hs⟩
      · left
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact h.symm
        · exact h' s hs
      · right
        refine ⟨t :: P, Q, s, by rw [hT]; rfl, ?_, hs⟩
        simp only [wulffPolyYSum] at hP
        simp only [wulffPolyYSum, List.map_cons, List.sum_cons, ← h, zero_smul, zero_add, hP]

theorem wpv_shoelace_zero : ∀ (T : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ), (∀ t ∈ T, t.2.2 = 0) →
    wulffPolyShoelace v (wulffPolyEdgesY T) = 0
  | [], v, _ => by simp [wulffPolyEdgesY, wulffPolyShoelace]
  | t :: T, v, h => by
    have ht := h t (by simp)
    have ih := wpv_shoelace_zero T (v + t.2.2 • wulffPolyDir t.1)
      (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [wulffPolyEdgesY, List.map_cons, wulffPolyShoelace] at ih ⊢
    rw [ih, ht]
    simp only [wulffPolyCross, zero_smul, add_zero]; ring

/-- Core estimate: a set lying in all edge half-planes of a closed polygon with `yᵢ ≥ 0` whose
first vertex also lies in them has Lebesgue measure at most half the shoelace sum. -/
theorem wpv_core (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (S : Set (ℝ × ℝ))
    (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hS : ∀ p ∈ S, wpvHalf p w T) (hw : wpvHalf w w T) :
    MeasureTheory.volume S ≤ ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) := by
  rcases wpv_first_pos T hy with h0 | ⟨P, Q, t, hT, hP, ht⟩
  · rw [wpv_shoelace_zero T w h0] at hpos; exact absurd hpos (lt_irrefl 0)
  have hu0 : t.2.2 • wulffPolyDir t.1 ≠ 0 := by
    intro h
    have h1 : t.2.2 * cos t.1 = 0 := by
      have := congrArg Prod.fst h
      simpa only [wulffPolyDir, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] using this
    have h2 : t.2.2 * sin t.1 = 0 := by
      have := congrArg Prod.snd h
      simpa only [wulffPolyDir, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] using this
    have h3 : t.2.2 ^ 2 = (t.2.2 * sin t.1) ^ 2 + (t.2.2 * cos t.1) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
    rw [h1, h2] at h3
    have : t.2.2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    exact ht.ne' this
  have hYsplit : t.2.2 • wulffPolyDir t.1 + wulffPolyYSum Q = 0 := by
    have := hY
    rw [hT] at this
    simp only [wulffPolyYSum] at hP this ⊢
    simpa only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hP,
      zero_add] using this
  have hT' : T = (P ++ [t]) ++ Q := by rw [hT]; simp
  have hv1 : w + wulffPolyYSum (P ++ [t]) = w + t.2.2 • wulffPolyDir t.1 := by
    simp only [wulffPolyYSum] at hP ⊢
    simp [List.map_append, List.sum_append, hP]
  have hcov : S ⊆ wpvFan w w T ∪
      {p | wulffPolyCross (t.2.2 • wulffPolyDir t.1) (p - w) = 0} := by
    intro p hp
    by_cases hN : wulffPolyCross (t.2.2 • wulffPolyDir t.1) (p - w) = 0
    · exact Or.inr hN
    left
    have hHp := hS p hp
    have hf : 0 < wulffPolyCross (w + t.2.2 • wulffPolyDir t.1 - w) (p - w) := by
      have h0 := hHp P Q t hT
      rw [hP, add_zero] at h0
      rw [add_sub_cancel_left]
      have he : wulffPolyCross (t.2.2 • wulffPolyDir t.1) (p - w) =
          t.2.2 * (wulffPolyCross w (wulffPolyDir t.1) - wulffPolyCross p (wulffPolyDir t.1)) := by
        simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      rw [he] at hN ⊢
      exact lt_of_le_of_ne (mul_nonneg ht.le (by linarith)) (Ne.symm hN)
    have hQ := wpv_half_append p (P ++ [t]) Q w (hT' ▸ hHp)
    rw [hv1] at hQ
    have hend : wulffPolyCross (w + t.2.2 • wulffPolyDir t.1 + wulffPolyYSum Q - w) (p - w) ≤ 0 := by
      rw [add_assoc, hYsplit, add_zero, sub_self]
      simp [wulffPolyCross]
    have hfan := wpv_cover w p Q _ (fun s hs => hy s (by rw [hT]; simp [hs])) hQ hf hend
    have hsub := wpv_fan_append w (P ++ [t]) Q w
    rw [hv1, ← hT'] at hsub
    exact hsub hfan
  obtain ⟨-, hvol⟩ := wpv_fan_vol w T w hy hw
  rw [wpv_fanSum_eq, hY] at hvol
  calc MeasureTheory.volume S
      ≤ MeasureTheory.volume (wpvFan w w T ∪
          {p | wulffPolyCross (t.2.2 • wulffPolyDir t.1) (p - w) = 0}) :=
        MeasureTheory.measure_mono hcov
    _ ≤ MeasureTheory.volume (wpvFan w w T) +
          MeasureTheory.volume {p | wulffPolyCross (t.2.2 • wulffPolyDir t.1) (p - w) = 0} :=
        MeasureTheory.measure_union_le _ _
    _ ≤ ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) := by
        rw [wpv_line_null w _ hu0, add_zero]
        simpa [wulffPolyCross] using hvol

/-! ### Main theorems -/

/-- **Lebesgue area of an admissible convex polygon.** The convex hull of the vertices of an
admissible convex closed polygon with `yᵢ ≥ 0` and positive shoelace sum has Lebesgue measure at
most half the shoelace sum. -/
theorem wulff_polygon_volume_le (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T)) :
    MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ≤
      ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) := by
  rw [← wulff_halfplanes_eq_convexHull w T hA hy hY]
  have hw : w ∈ wulffPolyHalfPlanes w T := by
    rw [wulff_halfplanes_eq_convexHull w T hA hy hY]
    exact subset_convexHull ℝ _ (by cases T <;> simp [wulffPolyVerts])
  exact wpv_core w T _ hy hY hpos (fun p hp => hp) hw

/-- **Wulff inequality with the Lebesgue area of a general Wulff shape.** For bounded `W` with `0`
in its interior and every closed polygonal walk `L` with nonnegative lengths and arbitrary edge
directions, `(2A(L)) · (2 · |W|) ≤ E_W(L)²`, `|W|` the Lebesgue measure of `W`. -/
theorem wulff_body_volume_energy_sq (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) ≤
      wulffWalkSetEnergy W L ^ 2 :=
  wulff_body_volume_energy_sq_of_polygon_area
    (fun w T hA hy hY hpos => wulff_polygon_volume_le w T hA hy hY hpos) W hW h0 v L hL hclosed

end Coelestis.Surface
