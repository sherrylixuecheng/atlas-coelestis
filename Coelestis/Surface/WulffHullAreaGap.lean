import Coelestis.Surface.WulffCircumscribedPolygon

/-!
# SF-09 · Uniform Minkowski constants and the area-gap lemma for nested convex sets

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffCircumscribedPolygon`: an
admissible facet angle list `φs`, closed length vectors on it, `Q(x) = B(x,x)` and the mixed form
`B(x,y) = ∑_{i<j} xᵢ yⱼ (dᵢ × dⱼ)`. For a closed facet walk `L` with per-direction lengths `x`,
`S = S(L)` its shoelace sum, `δ = Q(x) − S`, `K` its vertex hull and `P_H` (lengths `z`) the
circumscribed facet polygon of `wulff_walk_circumscribed_facet_polygon`.

**Results.**
* `wulff_polygon_minkowski_stability_uniform`: the constant of `wulff_polygon_minkowski_stability` can be chosen uniformly
  over all reference vectors `y` on the angles `φs` with `|yᵢ| ≤ M` and `Q(y) ≥ σ > 0`.
* `wulff_walk_circumscribed_stability_uniform`: the constant of `wulff_walk_circumscribed_stability` is uniform over all facet
  lists `T` on the angles `φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ > 0`.
* `wulff_walk_circumscribed_near_rearrangement_uniform`: the same for `wulff_walk_circumscribed_near_rearrangement`.
* `convex_hausdorff_of_area_gap`: for compact convex `K` inside a convex `P` of diameter `≤ D`
  (sup norm) with `|K| > 0`, every point of `P` is within `2D √((|P| − |K|)/|K|)` of `K`. Together
  with `K ⊆ P` this is a Hausdorff bound from the area gap and the area floor `|K|`.
* `wulff_walk_hull_stable_of_area_floor` (conditional assembly): if a facet walk with `S > 0`
  satisfies a hull area floor `S − f ≤ 2|K|` with `S − f > 0`, then `K` and the translate
  `(w − λ v') + λ R(L)` of a dilate of its convex rearrangement are within Hausdorff distance
  `η + 4 (∑ zᵢ) √((Q(z) − (S − f))/(S − f))` (sup norm), with `C η² ≤ (S + |T|δ/2)² − (S − f) Q(x)`
  and `Q(z) Q(x) ≤ (S + |T|δ/2)²`. The floor is an explicit hypothesis: it is the one input of the
  run-free hull stability not proved here.

**Assumptions.** Admissible angles; the box `|xᵢ| ≤ M` and the floor `Q(x) ≥ σ > 0` for the uniform
constants (a compact family of reference vectors); for the area-gap lemma `K` compact and convex,
`P` convex, `K ⊆ P`, a diameter bound `D` for `P` and `|K| > 0`.

**Not covered.** The hull area floor `2|K| ≥ S(L) − f(δ)` uniformly in the number of edges (round-20
step 1). Numerically (round 22, scratch scripts) `S − 2|K| ≤ δ/2` holds on every walk tested and is
attained by twice-traversed convex polygons; a proof needs winding numbers (it follows from the
crystalline form `Q(x) ≥ 2 ∫ w²` of an isoperimetric inequality for the winding-number function
`w` of the walk, which is not formalized). Hence the run-free hull stability is still open.

**Proof sketch.** Uniform constant: on the compact set of pairs `(y, z)` with `y` in the box,
`y` closed, `Q(y) ≥ σ`, `z` supported on the indices of `φs`, closed, `B(z, y) = 0`, `∑ zᵢ² = 1`,
the continuous function `Q(z)` attains its maximum, which is negative by `wulff_polygon_minkowski_stability` at that `y`
(`wms_core`); normalisation and the algebra of `wulff_polygon_minkowski_stability` give the inequality. `wulff_walk_circumscribed_stability`/`wulff_walk_circumscribed_near_rearrangement` are then
rerun with this constant (`C = c σ / (|φs| + 1)` for .56). Area gap: if `p ∈ P` is farther than `r`
from `K`, separate `p` from the closed convex set `K + B(0, r)` by a linear functional `f`
(Hahn–Banach); with `m = |f(1,0)| + |f(0,1)|`, `f ≤ u − r m` on `K` and `f(p) > u`, while
`f(p) − f(k) ≤ m D`. The homothetic copy of `K` with centre `p` and ratio `t = r/(2D)` lies in `P`
(convexity) and in `{f > u − r m/2}`, so it is disjoint from `K`; its area is `t² |K|`, hence
`|K| + t² |K| ≤ |P|`. The point-distance bound follows by taking `r` between the bound and the
distance from `p` to `K` (attained, `K` compact).
The assembly combines `wulff_walk_circumscribed_near_rearrangement`, the area-gap lemma for `K ⊆ P_H` (diameter of `P_H` at most
`2 ∑ zᵢ`, from `wulff_poly_hull_lipschitz` with `λ = 0`; `|P_H| = Q(z)/2` by `wulff_polygon_volume_eq`) and the floor.

Catalogue: SF-09.

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

open Set MeasureTheory

/-! ### Joint continuity and the uniform coercivity constant -/

theorem wuf_M_cont : ∀ (φs : List ℝ),
    Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => wmsM φs p.1 p.2
  | [] => continuous_const
  | c :: l => by
    have hsh : Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
        ((fun i => p.1 (i + 1)), (fun i => p.2 (i + 1))) :=
      (continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_fst).prodMk
        (continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_snd)
    have hS : Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => wmsS l (fun i => p.2 (i + 1)) :=
      (wms_S_cont l).comp (continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_snd)
    simp only [wms_M_cons, wulffPolyCross]
    exact (((continuous_apply 0).comp continuous_fst).mul
      ((continuous_const.mul (continuous_snd.comp hS)).sub
        (continuous_const.mul (continuous_fst.comp hS)))).add ((wuf_M_cont l).comp hsh)

/-- `Q` is negative definite on the closed vectors `B`-orthogonal to `y`, with one constant for all
closed `y` in the box `|yᵢ| ≤ M` with `Q(y) ≥ σ > 0`. -/
theorem wuf_core (φs : List ℝ) (hA : WulffPolyAngles φs) (M σ : ℝ) (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ M) → wmsS φs y = 0 → σ ≤ wmsM φs y y →
      ∀ z : ℕ → ℝ, (∀ i, φs.length ≤ i → z i = 0) → wmsS φs z = 0 →
        wmsM φs z y = 0 → c * wmsN φs z ≤ -wmsM φs z z := by
  obtain ⟨K, hKdef⟩ : ∃ K : Set ((ℕ → ℝ) × (ℕ → ℝ)), K =
      ((Set.pi univ fun _ => Icc (-M) M) ×ˢ (Set.pi univ fun _ => Icc (-1 : ℝ) 1)) ∩
        {p | wmsS φs p.1 = 0} ∩ {p | σ ≤ wmsM φs p.1 p.1} ∩
        {p | ∀ i, φs.length ≤ i → p.2 i = 0} ∩ {p | wmsS φs p.2 = 0} ∩
        {p | wmsM φs p.2 p.1 = 0} ∩ {p | wmsN φs p.2 = 1} := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    refine ((((((((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)).inter_right ?_).inter_right ?_).inter_right
        ?_).inter_right ?_).inter_right ?_).inter_right ?_)
    · exact isClosed_eq ((wms_S_cont φs).comp continuous_fst) continuous_const
    · exact isClosed_le continuous_const ((wms_Q_cont φs).comp continuous_fst)
    · have : {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ i, φs.length ≤ i → p.2 i = 0} =
          ⋂ i, ⋂ (_ : φs.length ≤ i), {p | p.2 i = 0} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
    · exact isClosed_eq ((wms_S_cont φs).comp continuous_snd) continuous_const
    · exact isClosed_eq ((wuf_M_cont φs).comp continuous_swap) continuous_const
    · exact isClosed_eq ((wms_N_cont φs).comp continuous_snd) continuous_const
  -- normalisation of a nonzero admissible `z`, paired with an admissible `y`
  have hnorm : ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ M) → wmsS φs y = 0 → σ ≤ wmsM φs y y →
      ∀ z : ℕ → ℝ, (∀ i, φs.length ≤ i → z i = 0) → wmsS φs z = 0 →
      wmsM φs z y = 0 → 0 < wmsN φs z →
      (y, fun i => (Real.sqrt (wmsN φs z))⁻¹ * z i) ∈ K ∧
        wmsM φs (fun i => (Real.sqrt (wmsN φs z))⁻¹ * z i)
          (fun i => (Real.sqrt (wmsN φs z))⁻¹ * z i) = (wmsN φs z)⁻¹ * wmsM φs z z := by
    intro y hy hyS hyQ z hzero hz hzy hpos
    set r := Real.sqrt (wmsN φs z) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = wmsN φs z := Real.sq_sqrt hpos.le
    have hSs : ∀ x : ℕ → ℝ, wmsS φs (fun i => r⁻¹ * x i) = r⁻¹ • wmsS φs x := by
      intro x; simpa using wms_S_lin r⁻¹ 0 φs x x
    have hMl : ∀ x x' : ℕ → ℝ, wmsM φs (fun i => r⁻¹ * x i) x' = r⁻¹ * wmsM φs x x' := by
      intro x x'; simpa using wms_M_lin_left r⁻¹ 0 φs x x x'
    have hMr : ∀ x x' : ℕ → ℝ, wmsM φs x (fun i => r⁻¹ * x' i) = r⁻¹ * wmsM φs x x' := by
      intro x x'; simpa using wms_M_lin_right r⁻¹ 0 φs x x' x'
    refine ⟨?_, ?_⟩
    · rw [hKdef]
      refine ⟨⟨⟨⟨⟨⟨⟨Set.mem_univ_pi.2 fun i => abs_le.1 (hy i), Set.mem_univ_pi.2 fun i => ?_⟩,
        hyS⟩, hyQ⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases hi : i < φs.length
        · have h1 : |z i| ≤ r := Real.abs_le_sqrt (wms_N_ge φs z i hi)
          have h2 : |r⁻¹ * z i| ≤ 1 := by
            rw [abs_mul, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one]; exact h1
          exact abs_le.1 h2
        · simp [hzero i (not_lt.1 hi)]
      · intro i hi
        show r⁻¹ * z i = 0
        rw [hzero i hi, mul_zero]
      · show wmsS φs _ = 0
        rw [hSs, hz, smul_zero]
      · show wmsM φs _ y = 0
        rw [hMl, hzy, mul_zero]
      · show wmsN φs _ = 1
        rw [wms_N_smul, inv_pow, hr2, inv_mul_cancel₀ hpos.ne']
    · rw [hMl, hMr, ← hr2]; ring
  by_cases hne : K.Nonempty
  · obtain ⟨p0, hp0, hmax⟩ :=
      hK.exists_isMaxOn hne ((wms_Q_cont φs).comp continuous_snd).continuousOn
    have hp0' := hp0
    rw [hKdef] at hp0'
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hS0⟩, hQ0⟩, hz0⟩, hZS⟩, hZB⟩, hZN⟩ := hp0'
    have hZN' : wmsN φs p0.2 = 1 := hZN
    obtain ⟨c0, hc0, hcore0⟩ := wms_core φs p0.1 hA hS0 (lt_of_lt_of_le hσ hQ0)
    have hm := hcore0 p0.2 hz0 hZS hZB
    rw [hZN', mul_one] at hm
    refine ⟨-wmsM φs p0.2 p0.2, by linarith, ?_⟩
    intro y hy hyS hyQ z hzero hz hzy
    obtain ⟨cy, -, hcorey⟩ := wms_core φs y hA hyS (lt_of_lt_of_le hσ hyQ)
    rcases (wms_N_nonneg φs z).eq_or_lt with h0 | hpos
    · have := hcorey z hzero hz hzy
      rw [← h0, mul_zero] at this ⊢
      exact this
    · obtain ⟨hmem, hQu⟩ := hnorm y hy hyS hyQ z hzero hz hzy hpos
      have hle := isMaxOn_iff.mp hmax _ hmem
      simp only [Function.comp] at hle
      rw [hQu] at hle
      have h3 := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h3
      linarith
  · refine ⟨1, one_pos, ?_⟩
    intro y hy hyS hyQ z hzero hz hzy
    obtain ⟨cy, -, hcorey⟩ := wms_core φs y hA hyS (lt_of_lt_of_le hσ hyQ)
    rcases (wms_N_nonneg φs z).eq_or_lt with h0 | hpos
    · have := hcorey z hzero hz hzy
      rw [← h0, mul_zero] at this ⊢
      exact this
    · exact (hne ⟨_, (hnorm y hy hyS hyQ z hzero hz hzy hpos).1⟩).elim

/-! ### Uniform quantitative Minkowski inequality -/

/-- **Quantitative Minkowski inequality with a uniform constant.** For admissible angles `φs`, a
box bound `M` and an area floor `σ > 0` there is `c > 0` such that every closed reference vector `y`
on `φs` with `|yᵢ| ≤ M` and `Q(y) ≥ σ` and every closed `x` on the same angles satisfy
`c ∑ᵢ (Q(y) xᵢ − B(x,y) yᵢ)² ≤ Q(y) (B(x,y)² − Q(x) Q(y))` (`wulff_polygon_minkowski_stability` with `c` independent of `y`). -/
theorem wulff_polygon_minkowski_stability_uniform (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.2| ≤ M) →
      wulffPolyYSum T = 0 → σ ≤ wulffPolyMixed (wulffPolyDiagY T) →
      ∀ T' : List (ℝ × ℝ × ℝ),
        T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
        wulffPolyXSum T' = 0 →
        c * (T'.map fun t => (wulffPolyMixed (wulffPolyDiagY T) * t.2.1 -
            wulffPolyMixed T' * t.2.2) ^ 2).sum ≤
          wulffPolyMixed (wulffPolyDiagY T) *
            (wulffPolyMixed T' ^ 2 - wulffPolyMixed (wulffPolyDiagX T') *
              wulffPolyMixed (wulffPolyDiagY T)) := by
  obtain ⟨c, hc, hcore⟩ := wuf_core φs hA |M| σ hσ
  refine ⟨c, hc, fun T hφ' hM hY hW T' hmap hX => ?_⟩
  have hφ : φs = T.map Prod.fst := hφ'.symm
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → ℝ, y = fun i => (T.getD i 0).2.2 := ⟨_, rfl⟩
  have hT : T = wmsL φs (fun i => (T.getD i 0).2.1) y := by
    rw [hφ, hydef]; exact wms_rep T T rfl
  have hTlen : T.length = φs.length := by rw [hφ, List.length_map]
  have hY' : wmsS φs y = 0 := by
    rw [← wms_ysum φs (fun i => (T.getD i 0).2.1) y, ← hT]; exact hY
  have hQ : wulffPolyMixed (wulffPolyDiagY T) = wmsM φs y y := by
    show _ = wulffPolyMixed (wmsL φs y y)
    rw [← wms_diagY φs (fun i => (T.getD i 0).2.1) y, ← hT]
  have hyM : ∀ i, |y i| ≤ |M| := by
    intro i
    by_cases hi : i < T.length
    · have hmem : T[i] ∈ T := List.getElem_mem hi
      have : y i = T[i].2.2 := by simp [hydef, List.getD_eq_getElem?_getD, hi]
      rw [this]
      exact (hM _ hmem).trans (le_abs_self M)
    · have : y i = 0 := by simp [hydef, List.getD_eq_getElem?_getD, not_lt.1 hi]
      rw [this, abs_zero]; exact abs_nonneg M
  rw [hQ] at hW ⊢
  have hlen : T'.length = φs.length := by
    rw [← hTlen]; simpa using congrArg List.length hmap
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, x = fun i => (T'.getD i 0).2.1 := ⟨_, rfl⟩
  have hx0 : ∀ i, φs.length ≤ i → x i = 0 := by
    intro i hi
    have hle : T'.length ≤ i := by omega
    simp [hxdef, List.getD_eq_getElem?_getD, hle]
  have hy0 : ∀ i, φs.length ≤ i → y i = 0 := by
    intro i hi
    have hle : T.length ≤ i := by omega
    simp [hydef, List.getD_eq_getElem?_getD, hle]
  have hT' : T' = wmsL φs x y := by rw [hφ, hxdef, hydef]; exact wms_rep T T' hmap
  subst hT'
  rw [wms_xsum] at hX
  rw [wms_diagX]
  change c * ((wmsL φs x y).map fun t => (wmsM φs y y * t.2.1 - wmsM φs x y * t.2.2) ^ 2).sum ≤
    wmsM φs y y * (wmsM φs x y ^ 2 - wmsM φs x x * wmsM φs y y)
  have hsq : ∀ q B : ℝ, (fun t : ℝ × ℝ × ℝ => (q * t.2.1 - B * t.2.2) ^ 2) =
      fun t => (q * t.2.1 + -B * t.2.2) ^ 2 := by
    intro q B; funext t; ring
  rw [hsq, wms_N_list]
  have hzero : ∀ i, φs.length ≤ i → wmsM φs y y * x i + -wmsM φs x y * y i = 0 := by
    intro i hi
    rw [hx0 i hi, hy0 i hi]; ring
  have hzS : wmsS φs (fun i => wmsM φs y y * x i + -wmsM φs x y * y i) = 0 := by
    rw [wms_S_lin, hX, hY', smul_zero, smul_zero, add_zero]
  have hzy : wmsM φs (fun i => wmsM φs y y * x i + -wmsM φs x y * y i) y = 0 := by
    rw [wms_M_lin_left]; ring
  have hsym : wmsM φs y x = wmsM φs x y := by
    have := wms_M_sym φs x y
    rw [hX, hY'] at this
    simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at this
    linarith
  have hzz : wmsM φs (fun i => wmsM φs y y * x i + -wmsM φs x y * y i)
      (fun i => wmsM φs y y * x i + -wmsM φs x y * y i) =
      wmsM φs y y * (wmsM φs y y * wmsM φs x x - wmsM φs x y ^ 2) := by
    rw [wms_M_lin_left, wms_M_lin_right, wms_M_lin_right, hsym]; ring
  have := hcore y hyM hY' hW _ hzero hzS hzy
  rw [hzz] at this
  linarith

/-! ### Helpers copied from round 21 (private there; merge at placement) -/

private theorem wuf_xsum_congr (A B : List (ℝ × ℝ × ℝ))
    (h : A.map (fun t => (t.1, t.2.1)) = B.map (fun t => (t.1, t.2.1))) :
    wulffPolyXSum A = wulffPolyXSum B := by
  have e : A.map (fun t => t.2.1 • wulffPolyDir t.1) = B.map (fun t => t.2.1 • wulffPolyDir t.1) := by
    have := congrArg (List.map (fun p : ℝ × ℝ => p.2 • wulffPolyDir p.1)) h
    simpa [List.map_map, Function.comp_def] using this
  simp only [wulffPolyXSum, e]

private theorem wuf_mixed_swap : ∀ U : List (ℝ × ℝ × ℝ),
    wulffPolyMixed U - wulffPolyMixed (wulffPolySwap U) =
      wulffPolyCross (wulffPolyXSum U) (wulffPolyYSum U)
  | [] => by simp [wulffPolyMixed, wulffPolySwap, wulffPolyXSum, wulffPolyYSum, wulffPolyCross]
  | t :: U => by
    have ih := wuf_mixed_swap U
    have hy : wulffPolyYSum (wulffPolySwap U) = wulffPolyXSum U := by
      simp [wulffPolyXSum, wulffPolyYSum, wulffPolySwap, List.map_map, Function.comp_def]
    have hsw : wulffPolySwap (t :: U) = (t.1, t.2.2, t.2.1) :: wulffPolySwap U := rfl
    have hX : wulffPolyXSum (t :: U) = t.2.1 • wulffPolyDir t.1 + wulffPolyXSum U := by
      simp [wulffPolyXSum]
    have hY : wulffPolyYSum (t :: U) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum U := by
      simp [wulffPolyYSum]
    rw [hsw, wulffPolyMixed, wulffPolyMixed, hX, hY, hy]
    simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at ih ⊢
    linear_combination ih

private theorem wuf_poly_verts_add : ∀ (U : List (ℝ × ℝ × ℝ)) (a b : ℝ × ℝ),
    wulffPolyVerts (a + b) U = (wulffPolyVerts b U).map (a + ·)
  | [], _, _ => rfl
  | t :: U, a, b => by
    simp only [wulffPolyVerts, List.map_cons]
    rw [show a + b + t.2.2 • wulffPolyDir t.1 = a + (b + t.2.2 • wulffPolyDir t.1) from
      add_assoc _ _ _, wuf_poly_verts_add U]

private theorem wuf_hull_poly_vadd (a : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)) :
    convexHull ℝ {u | u ∈ wulffPolyVerts a U} = a +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts 0 U} := by
  have h := wuf_poly_verts_add U a 0
  rw [add_zero] at h
  rw [← convexHull_vadd, h]
  congr 1
  ext u
  simp [Set.mem_vadd_set]

private theorem wuf_verts_congr : ∀ (U T : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ),
    U.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      wulffPolyVerts b U = wulffPolyVerts b T
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: U, t :: T, b, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [wulffPolyVerts]
    rw [h1, h2, wuf_verts_congr U T _ h3]

private theorem wuf_cs {α : Type*} (f : α → ℝ) : ∀ U : List α,
    (U.map fun t => |f t|).sum ^ 2 ≤ U.length * (U.map fun t => f t ^ 2).sum
  | [] => by simp
  | t :: U => by
    have ih := wuf_cs f U
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    have hs : 0 ≤ (U.map fun t => |f t|).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact abs_nonneg _
    have hS : 0 ≤ (U.map fun t => f t ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact sq_nonneg _
    set s := (U.map fun t => |f t|).sum
    set S := (U.map fun t => f t ^ 2).sum
    set n : ℝ := (U.length : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have ha : |f t| ^ 2 = f t ^ 2 := sq_abs _
    have ha0 := abs_nonneg (f t)
    have key : 2 * |f t| * s ≤ n * |f t| ^ 2 + S := by
      rcases hn0.eq_or_lt with h0 | hpos
      · rw [← h0] at ih ⊢
        have : s = 0 := le_antisymm (by nlinarith) hs
        rw [this]
        nlinarith
      · have h2 : n * (2 * |f t| * s) ≤ n * (n * |f t| ^ 2 + S) := by
          nlinarith [sq_nonneg (n * |f t| - s)]
        exact le_of_mul_le_mul_left h2 hpos
    rw [ha] at key
    nlinarith [key, ih, ha]

/-! ### Uniform constants for the circumscribed facet polygon -/

/-- **`wulff_walk_circumscribed_stability` with a uniform constant.** For admissible angles `φs`, a box bound `M` and a floor
`σ > 0` there is `c > 0` such that for every facet list `T` on `φs` with `|xᵢ| ≤ M` and
`Q(x) ≥ σ`, every closed facet walk with lengths `x` and `S(L) > 0` has a circumscribed facet
polygon (`wulff_walk_circumscribed_facet_polygon`) with `c ∑ᵢ (Q(x) zᵢ − B(x,z) xᵢ)² ≤ Q(x) ((S + |T| δ/2)² − Q(z) Q(x))`. -/
theorem wulff_walk_circumscribed_stability_uniform (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
        convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
          wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
        wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
        c * (Z.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.2 -
            wulffPolyMixed Z * t.2.1) ^ 2).sum ≤
          wulffPolyMixed (wulffPolyDiagX T) *
            ((wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T)) := by
  obtain ⟨c, hc, hunif⟩ := wulff_polygon_minkowski_stability_uniform φs hA M σ hσ
  refine ⟨c, hc, ?_⟩
  intro T hφ hM hσQ v L hL hdir hlen hclosed hpos
  have hAT : WulffPolyAngles (T.map Prod.fst) := by rw [hφ]; exact hA
  have hQ : 0 < wulffPolyMixed (wulffPolyDiagX T) := lt_of_lt_of_le hσ hσQ
  obtain ⟨hX, -⟩ := wulff_walk_area_le v v T L hAT hL hdir hlen hclosed
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = wulffPolyDiagX T := ⟨_, rfl⟩
  have hφ0 : T₀.map Prod.fst = φs := by
    rw [← hφ]; simp [hT₀, wulffPolyDiagX, List.map_map, Function.comp_def]
  have hM0 : ∀ t ∈ T₀, |t.2.2| ≤ M := by
    intro t ht
    rw [hT₀, wulffPolyDiagX] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact hM s hs
  have hY0 : wulffPolyYSum T₀ = 0 := by
    have : wulffPolyYSum T₀ = wulffPolyXSum T := by
      simp [hT₀, wulffPolyXSum, wulffPolyYSum, wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [this, hX]
  have hD0 : wulffPolyDiagY T₀ = T₀ := by
    simp [hT₀, wulffPolyDiagY, wulffPolyDiagX, List.map_map, Function.comp_def]
  have hW0 : σ ≤ wulffPolyMixed (wulffPolyDiagY T₀) := by rw [hD0, hT₀]; exact hσQ
  have hstab := hunif T₀ hφ0 hM0 hY0 hW0
  obtain ⟨w, Z, hZx, hzZ, hYZ, -, -, hKsub, -, hvol, hQz, hE⟩ :=
    wulff_walk_circumscribed_facet_polygon v T L hAT hL hdir hlen hclosed hpos.ne'
  refine ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hE, ?_⟩
  obtain ⟨T', hT'def⟩ : ∃ T', T' = wulffPolySwap Z := ⟨_, rfl⟩
  have hT'map : T'.map (fun t => (t.1, t.2.2)) = T₀.map (fun t => (t.1, t.2.2)) := by
    have e1 : T'.map (fun t => (t.1, t.2.2)) = Z.map (fun t => (t.1, t.2.1)) := by
      simp [hT'def, wulffPolySwap, List.map_map, Function.comp_def]
    have e2 : T₀.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.1)) := by
      simp [hT₀, wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e1, e2, hZx]
  have hXT' : wulffPolyXSum T' = 0 := by
    have : wulffPolyXSum T' = wulffPolyYSum Z := by
      simp [hT'def, wulffPolySwap, wulffPolyXSum, wulffPolyYSum, List.map_map, Function.comp_def]
    rw [this, hYZ]
  have h42 := hstab T' hT'map hXT'
  have hXZ : wulffPolyXSum Z = 0 := by rw [wuf_xsum_congr Z T hZx]; exact hX
  have hsym : wulffPolyMixed T' = wulffPolyMixed Z := by
    have := wuf_mixed_swap Z
    rw [hXZ, hYZ] at this
    simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at this
    rw [hT'def]
    linarith
  have hdiag : wulffPolyDiagX T' = wulffPolyDiagY Z := by
    simp [hT'def, wulffPolySwap, wulffPolyDiagX, wulffPolyDiagY, List.map_map, Function.comp_def]
  rw [hD0, hT₀, hsym, hdiag, ← hQz] at h42
  have hlist : (T'.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.1 -
        wulffPolyMixed Z * t.2.2) ^ 2) =
      (Z.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.2 - wulffPolyMixed Z * t.2.1) ^ 2) := by
    rw [hT'def]
    simp [wulffPolySwap, List.map_map, Function.comp_def]
  rw [hlist] at h42
  have h52 := wulff_walk_hull_energy_gap_facets v v T L hAT hL hdir hlen hclosed
  rw [wulffPolyShoelace_eq_mixed v T hX, ← hE] at h52
  obtain ⟨hlo, hhi⟩ := h52
  have hB0 : 0 ≤ wulffPolyMixed Z := by linarith
  have hsq : wulffPolyMixed Z ^ 2 ≤ (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
      (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 := by
    nlinarith
  have := mul_le_mul_of_nonneg_left hsq hQ.le
  nlinarith [h42, this]

/-- **`wulff_walk_circumscribed_near_rearrangement` with a uniform constant.** For admissible angles `φs`, a box bound `M` and a floor
`σ > 0` there is `C > 0` such that for every facet list `T` on `φs` with `|xᵢ| ≤ M` and
`Q(x) ≥ σ`, every closed facet walk with lengths `x` and `S(L) > 0` has a circumscribed facet
polygon `P_H` (lengths `z`) with, for `λ = B(x,z)/Q(x)` and `η = ∑ᵢ |zᵢ − λ xᵢ|`,
`C η² ≤ (S + |T|δ/2)² − Q(z) Q(x)`, and `P_H` and `(w − λ v') + λ R(L)` within Hausdorff distance
`η` (sup norm). -/
theorem wulff_walk_circumscribed_near_rearrangement_uniform (φs : List ℝ)
    (hA : WulffPolyAngles φs) (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
        convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
          wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
        wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖p - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
              ‖p - ((w - lam • v') + lam • q)‖ ≤ η) := by
  obtain ⟨c, hc, h55⟩ := wulff_walk_circumscribed_stability_uniform φs hA M σ hσ
  have hn1 : (0 : ℝ) < φs.length + 1 := by positivity
  refine ⟨c * σ / (φs.length + 1), div_pos (mul_pos hc hσ) hn1, ?_⟩
  intro T hφ hM hσQ v v' L hL hdir hlen hclosed hpos
  have hTl : (T.length : ℝ) = φs.length := by rw [← hφ, List.length_map]
  set Qx := wulffPolyMixed (wulffPolyDiagX T) with hQxdef
  have hQ : 0 < Qx := lt_of_lt_of_le hσ hσQ
  obtain ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hE, hineq⟩ :=
    h55 T hφ hM hσQ v L hL hdir hlen hclosed hpos
  refine ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hE, ?_⟩
  intro lam η hlam hη
  have hlen' : Z.length = T.length := by
    have := congrArg List.length hZx
    simpa using this
  have hU1 : (wulffPolyDiagX (wulffPolySwap Z)).map (fun t => (t.1, t.2.2)) =
      Z.map (fun t => (t.1, t.2.2)) := by
    simp [wulffPolyDiagX, wulffPolySwap, List.map_map, Function.comp_def]
  have hU2 : (wulffPolySwap Z).map (fun t => (t.1, t.2.2)) =
      (wulffPolyDiagX T).map (fun t => (t.1, t.2.2)) := by
    have e1 : (wulffPolySwap Z).map (fun t => (t.1, t.2.2)) = Z.map (fun t => (t.1, t.2.1)) := by
      simp [wulffPolySwap, List.map_map, Function.comp_def]
    have e2 : (wulffPolyDiagX T).map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.1)) := by
      simp [wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e1, e2, hZx]
  have hηU : ((wulffPolySwap Z).map fun t => |t.2.1 - lam * t.2.2|).sum = η := by
    rw [hη]
    simp [wulffPolySwap, List.map_map, Function.comp_def]
  have hLip := wulff_poly_hull_lipschitz lam (wulffPolySwap Z) (lam • v') v'
  rw [sub_self, norm_zero, zero_add, hηU, wuf_verts_congr _ _ (lam • v') hU1,
    wuf_verts_congr _ _ v' hU2] at hLip
  have htr : ∀ p : ℝ × ℝ, p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ↔
      p - (w - lam • v') ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (lam • v') Z} := by
    intro p
    rw [wuf_hull_poly_vadd w, wuf_hull_poly_vadd (lam • v'), Set.mem_vadd_set_iff_neg_vadd_mem,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add,
      show -(lam • v') + (p - (w - lam • v')) = -w + p by abel]
  have hnorm : ∀ p q : ℝ × ℝ,
      p - ((w - lam • v') + lam • q) = (p - (w - lam • v')) - lam • q := fun p q => by abel
  refine ⟨?_, ?_, ?_⟩
  · set R := (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
        (Qx - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
      wulffPolyShoelace w (wulffPolyEdgesY Z) * Qx with hRdef
    set Sq2 := (Z.map fun t => (t.2.2 - lam * t.2.1) ^ 2).sum with hSq2
    have hsq : (Z.map fun t => (Qx * t.2.2 - wulffPolyMixed Z * t.2.1) ^ 2).sum = Qx ^ 2 * Sq2 := by
      rw [hSq2, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [hlam]
      field_simp
    rw [hsq] at hineq
    have hSq0 : 0 ≤ Sq2 := List.sum_nonneg fun x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact sq_nonneg _
    have h1 : c * Qx * Sq2 ≤ R := by
      have : Qx * (c * Qx * Sq2) ≤ Qx * R := by nlinarith [hineq]
      exact le_of_mul_le_mul_left this hQ
    have h1' : c * σ * Sq2 ≤ R := by
      have : c * σ * Sq2 ≤ c * Qx * Sq2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσQ hc.le) hSq0
      linarith
    have hcs := wuf_cs (fun t : ℝ × ℝ × ℝ => t.2.2 - lam * t.2.1) Z
    beta_reduce at hcs
    rw [hlen', ← hη, ← hSq2, hTl] at hcs
    have h2 : η ^ 2 ≤ (φs.length + 1) * Sq2 := by nlinarith
    calc c * σ / (φs.length + 1) * η ^ 2 ≤ c * σ / (φs.length + 1) * ((φs.length + 1) * Sq2) :=
          mul_le_mul_of_nonneg_left h2 (div_pos (mul_pos hc hσ) hn1).le
      _ = c * σ * Sq2 := by
          have hn1' : (φs.length : ℝ) + 1 ≠ 0 := hn1.ne'
          field_simp
      _ ≤ R := h1'
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := hLip.1 _ ((htr p).1 hp)
    exact ⟨q, hq, by rw [hnorm]; exact hpq⟩
  · intro q hq
    obtain ⟨p', hp', hpq⟩ := hLip.2 q hq
    refine ⟨p' + (w - lam • v'), (htr _).2 (by rwa [add_sub_cancel_right]), ?_⟩
    rw [hnorm, add_sub_cancel_right]
    exact hpq

/-! ### Area gap of nested convex sets controls the Hausdorff distance -/

theorem wuf_clm_apply (f : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ) :
    f x = x.1 * f (1, 0) + x.2 * f (0, 1) := by
  have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem wuf_clm_le (f : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ) :
    f x ≤ (|f (1, 0)| + |f (0, 1)|) * ‖x‖ := by
  rw [wuf_clm_apply]
  have h1 : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_snd_le x
  have e1 : x.1 * f (1, 0) ≤ ‖x‖ * |f (1, 0)| :=
    calc x.1 * f (1, 0) ≤ |x.1 * f (1, 0)| := le_abs_self _
      _ = |x.1| * |f (1, 0)| := abs_mul _ _
      _ ≤ ‖x‖ * |f (1, 0)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have e2 : x.2 * f (0, 1) ≤ ‖x‖ * |f (0, 1)| :=
    calc x.2 * f (0, 1) ≤ |x.2 * f (0, 1)| := le_abs_self _
      _ = |x.2| * |f (0, 1)| := abs_mul _ _
      _ ≤ ‖x‖ * |f (0, 1)| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have e3 : (|f (1, 0)| + |f (0, 1)|) * ‖x‖ = ‖x‖ * |f (1, 0)| + ‖x‖ * |f (0, 1)| := by ring
  linarith

theorem wuf_clm_attain (f : ℝ × ℝ →L[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ b : ℝ × ℝ, ‖b‖ ≤ r ∧ f b = r * (|f (1, 0)| + |f (0, 1)|) := by
  refine ⟨(if 0 ≤ f (1, 0) then r else -r, if 0 ≤ f (0, 1) then r else -r), ?_, ?_⟩
  · rw [Prod.norm_def]
    apply max_le <;> split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hr]
  · rw [wuf_clm_apply]
    simp only
    split_ifs with ha hb hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]; ring
    · rw [abs_of_nonneg ha, abs_of_neg (not_le.1 hb)]; ring
    · rw [abs_of_neg (not_le.1 ha), abs_of_nonneg hb]; ring
    · rw [abs_of_neg (not_le.1 ha), abs_of_neg (not_le.1 hb)]; ring

/-- If `p ∈ P` is farther than `r` from every point of `K`, then `|K| + (r/(2D))² |K| ≤ |P|`. -/
theorem wuf_area_gap_far (K P : Set (ℝ × ℝ)) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hP : Convex ℝ P) (hKP : K ⊆ P) (D : ℝ) (hD : ∀ p ∈ P, ∀ q ∈ P, ‖p - q‖ ≤ D)
    (p : ℝ × ℝ) (hp : p ∈ P) (r : ℝ) (hr : 0 < r) (hfar : ∀ k ∈ K, r < ‖p - k‖) :
    (volume K).toReal + (r / (2 * D)) ^ 2 * (volume K).toReal ≤ (volume P).toReal := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hPb : volume P < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun q hq => ?_) (measure_closedBall_lt_top (x := p) (r := D))
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hD q hq p hp
  have hsc : Convex ℝ (K + Metric.closedBall (0 : ℝ × ℝ) r) := hKc.add (convex_closedBall 0 r)
  have hscl : IsClosed (K + Metric.closedBall (0 : ℝ × ℝ) r) :=
    Metric.isClosed_closedBall.add_left_of_isCompact hK
  have hps : p ∉ K + Metric.closedBall (0 : ℝ × ℝ) r := by
    rintro ⟨k, hk, b, hb, hkb⟩
    have h1 := hfar k hk
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h2 : p - k = b := by rw [← hkb]; exact add_sub_cancel_left k b
    rw [h2] at h1
    linarith
  obtain ⟨f, u, hfs, hfp⟩ := geometric_hahn_banach_closed_point hsc hscl hps
  have hm0 : 0 ≤ |f (1, 0)| + |f (0, 1)| := by positivity
  obtain ⟨b, hb, hfb⟩ := wuf_clm_attain f hr.le
  have hK1 : ∀ k ∈ K, f k + r * (|f (1, 0)| + |f (0, 1)|) < u := by
    intro k hk
    have := hfs (k + b) (Set.add_mem_add hk (by rw [Metric.mem_closedBall, dist_zero_right]; exact hb))
    rw [map_add, hfb] at this
    exact this
  set t := r / (2 * D) with htdef
  have hHform : ∀ k, AffineMap.homothety p t k = p + t • (k - p) := by
    intro k
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hHP : AffineMap.homothety p t '' K ⊆ P := by
    rintro _ ⟨k, hk, rfl⟩
    rw [hHform]
    have hkD := hfar k hk
    have hD' : ‖p - k‖ ≤ D := hD p hp k (hKP hk)
    have hDpos : 0 < D := by linarith
    refine hP.add_smul_sub_mem hp (hKP hk) ⟨by positivity, ?_⟩
    rw [htdef, div_le_one (by positivity)]
    linarith
  have hdisj : Disjoint K (AffineMap.homothety p t '' K) := by
    rw [Set.disjoint_left]
    rintro k' hk' ⟨k, hk, hkk⟩
    rw [hHform] at hkk
    have hkD := hfar k hk
    have hD' : ‖p - k‖ ≤ D := hD p hp k (hKP hk)
    have hDpos : 0 < D := by linarith
    have h1 := hK1 k' hk'
    have h2 : f p - f k ≤ (|f (1, 0)| + |f (0, 1)|) * D := by
      have := wuf_clm_le f (p - k)
      rw [map_sub] at this
      nlinarith [norm_nonneg (p - k)]
    have h3 : f k' = f p - t * (f p - f k) := by
      rw [← hkk, map_add, map_smul, map_sub, smul_eq_mul]; ring
    have htpos : 0 ≤ t := by positivity
    have ht : t * ((|f (1, 0)| + |f (0, 1)|) * D) = r * (|f (1, 0)| + |f (0, 1)|) / 2 := by
      rw [htdef]; field_simp
    have h4 : t * (f p - f k) ≤ r * (|f (1, 0)| + |f (0, 1)|) / 2 := by
      rw [← ht]; exact mul_le_mul_of_nonneg_left h2 htpos
    have h5 : 0 ≤ r * (|f (1, 0)| + |f (0, 1)|) := mul_nonneg hr.le hm0
    linarith
  have hHmeas : MeasurableSet (AffineMap.homothety p t '' K) :=
    (hK.image (AffineMap.homothety p t).continuous_of_finiteDimensional).isClosed.measurableSet
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hvolH : volume (AffineMap.homothety p t '' K) = ENNReal.ofReal (t ^ 2) * volume K := by
    rw [Measure.addHaar_image_homothety, hfr, abs_of_nonneg (sq_nonneg t)]
  have hU : volume (K ∪ AffineMap.homothety p t '' K) ≤ volume P :=
    measure_mono (Set.union_subset hKP hHP)
  rw [measure_union hdisj hHmeas, hvolH] at hU
  have hKfin : volume K < ⊤ := hK.measure_lt_top
  have h := ENNReal.toReal_mono hPb.ne hU
  rw [ENNReal.toReal_add hKfin.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)] at h
  exact h

/-- **Area gap and area floor give Hausdorff closeness (nested convex sets, sup norm).** Let
`K ⊆ P ⊆ ℝ²` with `K` compact and convex, `P` convex with diameter at most `D` and `|K| > 0`
(Lebesgue measure). Every point of `P` lies within `2D √((|P| − |K|)/|K|)` of `K`. -/
theorem convex_hausdorff_of_area_gap (K P : Set (ℝ × ℝ)) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hP : Convex ℝ P) (hKP : K ⊆ P) (D : ℝ) (hD : ∀ p ∈ P, ∀ q ∈ P, ‖p - q‖ ≤ D)
    (hpos : 0 < (volume K).toReal) :
    ∀ p ∈ P, ∃ k ∈ K, ‖p - k‖ ≤
      2 * D * Real.sqrt (((volume P).toReal - (volume K).toReal) / (volume K).toReal) := by
  intro p hp
  have hne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hpos
    simp at hpos
  obtain ⟨k0, hk0, hmin⟩ := hK.exists_isMinOn hne (f := fun k => ‖p - k‖)
    ((continuous_const.sub continuous_id).norm).continuousOn
  by_contra hcon
  push Not at hcon
  set a := (volume K).toReal with ha
  set g := (volume P).toReal - a with hg
  set r0 := 2 * D * Real.sqrt (g / a) with hr0def
  have h1 : r0 < ‖p - k0‖ := hcon k0 hk0
  have hD0 : 0 ≤ D := by
    have := hD p hp p hp
    rw [sub_self, norm_zero] at this
    exact this
  have hr0 : 0 ≤ r0 := by positivity
  have hDk : ‖p - k0‖ ≤ D := hD p hp k0 (hKP hk0)
  have hDpos : 0 < D := by linarith
  set r := (r0 + ‖p - k0‖) / 2 with hrdef
  have hrpos : 0 < r := by linarith
  have hfar : ∀ k ∈ K, r < ‖p - k‖ := by
    intro k hk
    have := isMinOn_iff.mp hmin k hk
    linarith
  have hgap := wuf_area_gap_far K P hK hKc hP hKP D hD p hp r hrpos hfar
  have h2D : 0 < 2 * D := by linarith
  have hsq : Real.sqrt (g / a) < r / (2 * D) := by
    rw [lt_div_iff₀ h2D]
    have : Real.sqrt (g / a) * (2 * D) = r0 := by rw [hr0def]; ring
    linarith
  have h3 : g / a < (r / (2 * D)) ^ 2 := (Real.sqrt_lt' (div_pos hrpos h2D)).1 hsq
  have h4 : g < (r / (2 * D)) ^ 2 * a := (div_lt_iff₀ hpos).1 h3
  linarith

/-! ### Conditional assembly: an area floor gives run-free hull stability -/

/-- Points of a convex facet polygon with nonnegative lengths `zᵢ` started at `w` lie within
`∑ zᵢ` of `w` (sup norm). -/
private theorem wuf_hull_bound (Z : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ) (hz : ∀ t ∈ Z, 0 ≤ t.2.2) :
    ∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z}, ‖p - w‖ ≤ (Z.map fun t => t.2.2).sum := by
  intro p hp
  have hU : wulffPolyVerts 0 (wulffPolyDiagX (wulffPolySwap Z)) = wulffPolyVerts 0 Z :=
    wuf_verts_congr _ _ 0 (by simp [wulffPolyDiagX, wulffPolySwap, List.map_map, Function.comp_def])
  have hL := (wulff_poly_hull_lipschitz 0 (wulffPolySwap Z) 0 0).1
  rw [hU] at hL
  rw [wuf_hull_poly_vadd w, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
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

/-- **Run-free hull stability, conditional on the hull area floor.** For admissible `T` there is
`C > 0` (depending only on `T`) such that every closed facet walk with lengths `x` (hypotheses of
`wulff_walk_area_le`), `S(L) > 0`, and an area floor `S − f ≤ 2|K|` with `S − f > 0` (`K` the vertex hull) has a
circumscribed facet polygon `P_H` (lengths `zᵢ ≥ 0`, `wulff_walk_circumscribed_facet_polygon`) with `Q(z) Q(x) ≤ (S + |T|δ/2)²`, and
for `λ = B(x,z)/Q(x)`, `η = ∑ᵢ |zᵢ − λ xᵢ|`: `C η² ≤ (S + |T|δ/2)² − (S − f) Q(x)`; every point of
`K` is within `η` of `(w − λ v') + λ R(L)`, and every point of `(w − λ v') + λ R(L)` is within
`η + 4 (∑ zᵢ) √((Q(z) − (S − f))/(S − f))` of `K` (sup norm). The floor is the only input not
proved here (round-20 step 1). -/
theorem wulff_walk_hull_stable_of_area_floor (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)) (f : ℝ), (∀ e ∈ L, 0 ≤ e.2) →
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
  obtain ⟨C, hC, h56⟩ := wulff_walk_circumscribed_near_rearrangement T hA
  refine ⟨C, hC, ?_⟩
  intro v v' L f hL hdir hlen hclosed hpos hsf hfloor
  obtain ⟨hX, hle⟩ := wulff_walk_area_le v v T L hA hL hdir hlen hclosed
  rw [wulffPolyShoelace_eq_mixed v T hX] at hle
  obtain ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, -, hH⟩ := h56 v v' L hL hdir hlen hclosed hpos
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
    have e1 := wuf_hull_bound Z w hzZ a ha
    have e2 := wuf_hull_bound Z w hzZ b hb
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
    rw [this]; exact hA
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

end Coelestis.Surface
