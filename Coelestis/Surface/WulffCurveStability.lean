import Coelestis.Surface.WulffLevelStrips

/-!
# SF-09 · Wulff stability without side conditions, for walks with arbitrary edge directions and for curves

**Theory.** Planar crystalline Wulff construction (rounds 1–25). For a facet walk `L` with
per-direction lengths `x`, `S(L)` is its shoelace sum (twice the signed area), `Q(x)` that of its
convex rearrangement `R(L)` and `δ = Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). For a convex Wulff polygon `W` with
facet list `T` (lengths `y`), `2|W| = Q(y)`, `E_W` is the anisotropic energy `∑ ℓ h_W(n)` (walks) or
`∫ h_W(γ')` (curves) and `D = E_W² − 2A·2|W| ≥ 0` the Wulff deficit.

**Results.**
* `wulff_walk_hull_stable_sqrt`: run-free hull stability with rate `√δ` and a uniform
  constant, with no lower bound on `S(L)` and without round 23/25's side condition `Q(x) < 3S(L)`.
  For `δ ≤ σ/4` that condition holds automatically (`3S − Q = 2Q − 3δ ≥ 2σ − 3σ/4 > 0`) and the
  round-23 assembly runs (circumscribed polygon `wulff_walk_circumscribed_near_rearrangement_uniform`, hull floor `wulff_walk_hull_floor`, area gap `convex_hausdorff_of_area_gap`,
  energy gap `wulff_walk_hull_energy_gap_facets` for `λ = B/Q → 1`); for `δ > σ/4` both sets lie within `|T|·M` of their
  first vertices (diameter bound), and `|T|·M ≤ (|T|·M/√(σ/4))·√δ`.
* `wulff_general_walk_hull_stable`: stability for closed walks with **arbitrary** edge
  directions: the vertex hull is within `K₁ √D` of `c + λW`, `λ = E_W(L)/(2|W|)`. Each edge is
  replaced by its two facet edges in the cone of consecutive facet directions (round 3's facet
  reduction, here with vertex tracking `whq_facet_reduce`: the old vertices stay vertices, each new
  vertex is within `√(gain/κ)` of an old one, `gain` the shoelace increase, `κ` the least positive
  `dₐ × d_b`); then Minkowski (SF-09.6) and its stability (`wulff_polygon_minkowski_stability`) for the reduced lengths,
  `wulff_walk_hull_stable_sqrt` for the reduced walk, and `wulff_poly_hull_lipschitz` to pass from `R` to `λW`. Runs play no role.
* `wulff_curve_hull_stable`: closed curves with absolutely continuous coordinates
  (Lipschitz and piecewise C¹ curves included): for every `ε > 0` there are `c`, `λ` with the curve
  within `K₁ √D + ε` of `c + λW` and `c + λW` within `K₁ √D + ε` of the convex hull of the curve.
  Inscribed polygons (round 16's mesh estimate `wca_mesh`: `E_W(Pₙ) ≤ E_W(γ)`, `2A(Pₙ) → 2A(γ)`)
  give `D(Pₙ) ≤ D + o(1)`; `wulff_general_walk_hull_stable` for one fine `Pₙ` and uniform continuity of `γ` finish.
* `wulff_curve_hull_stable_lipschitz`: the same for Lipschitz closed curves.

**Assumptions.** Admissible angles `φs`, box `|xᵢ| ≤ M`, floor `Q(x) ≥ σ > 0`, `wulff_walk_area_le`
hypotheses. `wulff_general_walk_hull_stable`/`wulff_curve_hull_stable`/`wulff_curve_hull_stable_lipschitz`: `W` the vertex hull of an admissible closed facet polygon with
`y ≥ 0`, positive area and positive support numbers at the facet normals (`0 ∈ interior W`, used
for the box bound `xᵢ ≤ E₀/γ₀`); energy bound `E₀`, area floor `σ > 0` (`S(L) ≥ σ`, resp.
`2A(γ) > σ`). The floor cannot be dropped (round 19's degenerate walk, `S = Q = 0`).

**Not covered.** Closeness of the curve to the boundary `∂(c + λW)` (only the hull form and the
one-sided curve-to-`c + λW` bound); the equality case `D = 0` as an exact statement without `ε`
(needs a compactness step for `(c, λ)`); rectifiable (BV) parametrizations; non-polygonal `W`;
dimension three.

**Proof sketch.** See the results; all constants are explicit in the proofs
(`K₀ = √(B₁/C) + (n+1)nM√(σ/4)/σ + 4Z₀√(2B₁/σ²) + nM/√(σ/4) + 1`, `B₁ = 2(nM)²n + n²σ`).

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-! ### Part A: run-free hull stability with a square-root rate, no side conditions -/

theorem whq_dir_norm (ψ : ℝ) : ‖wulffPolyDir ψ‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp only [wulffPolyDir, Real.norm_eq_abs]
  exact max_le (abs_cos_le_one ψ) (abs_sin_le_one ψ)

theorem whq_sum_le {α : Type*} (f g : α → ℝ) : ∀ l : List α, (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := whq_sum_le f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    linarith

theorem whq_sum_nonneg {α : Type*} (f : α → ℝ) : ∀ l : List α, (∀ a ∈ l, 0 ≤ f a) →
    0 ≤ (l.map f).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := whq_sum_nonneg f l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    linarith

theorem whq_sum_le_card {α : Type*} (f : α → ℝ) (m : ℝ) : ∀ l : List α, (∀ a ∈ l, f a ≤ m) →
    (l.map f).sum ≤ l.length * m
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := whq_sum_le_card f m l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    linarith

theorem whq_ysum_abs : ∀ U : List (ℝ × ℝ × ℝ),
    |(wulffPolyYSum U).1| + |(wulffPolyYSum U).2| ≤ 2 * (U.map fun t => |t.2.2|).sum
  | [] => by simp [wulffPolyYSum]
  | t :: U => by
    have ih := whq_ysum_abs U
    have e : wulffPolyYSum (t :: U) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum U := by
      simp [wulffPolyYSum]
    rw [e]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, wulffPolyDir,
      List.map_cons, List.sum_cons]
    have h1 : |t.2.2 * cos t.1| ≤ |t.2.2| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have h2 : |t.2.2 * sin t.1| ≤ |t.2.2| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have a1 := abs_add_le (t.2.2 * cos t.1) (wulffPolyYSum U).1
    have a2 := abs_add_le (t.2.2 * sin t.1) (wulffPolyYSum U).2
    linarith

/-- `|B(x,y)| ≤ 2 (∑|xᵢ|)(∑|yᵢ|)`. -/
theorem whq_mixed_abs : ∀ U : List (ℝ × ℝ × ℝ),
    |wulffPolyMixed U| ≤ 2 * (U.map fun t => |t.2.1|).sum * (U.map fun t => |t.2.2|).sum
  | [] => by simp [wulffPolyMixed]
  | t :: U => by
    have ih := whq_mixed_abs U
    have hy := whq_ysum_abs U
    simp only [wulffPolyMixed, List.map_cons, List.sum_cons]
    set X := (U.map fun t => |t.2.1|).sum with hXdef
    set Y := (U.map fun t => |t.2.2|).sum with hYdef
    have hX0 : 0 ≤ X := whq_sum_nonneg _ U fun _ _ => abs_nonneg _
    have hY0 : 0 ≤ Y := whq_sum_nonneg _ U fun _ _ => abs_nonneg _
    have hc : |wulffPolyCross (wulffPolyDir t.1) (wulffPolyYSum U)| ≤ 2 * Y := by
      simp only [wulffPolyCross, wulffPolyDir]
      have b1 : |cos t.1 * (wulffPolyYSum U).2| ≤ |(wulffPolyYSum U).2| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      have b2 : |sin t.1 * (wulffPolyYSum U).1| ≤ |(wulffPolyYSum U).1| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
      have b3 := abs_add_le (cos t.1 * (wulffPolyYSum U).2) (-(sin t.1 * (wulffPolyYSum U).1))
      rw [abs_neg, ← sub_eq_add_neg] at b3
      linarith
    have k1 : |t.2.1 * wulffPolyCross (wulffPolyDir t.1) (wulffPolyYSum U)| ≤ |t.2.1| * (2 * Y) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    have k2 := abs_add_le (t.2.1 * wulffPolyCross (wulffPolyDir t.1) (wulffPolyYSum U))
      (wulffPolyMixed U)
    nlinarith [mul_nonneg (abs_nonneg t.2.1) (abs_nonneg t.2.2), mul_nonneg hX0 (abs_nonneg t.2.2)]

/-- Vertices of a polygon started at `a` lie within `∑ |yᵢ|` of `a` (sup norm). -/
theorem whq_poly_verts_near : ∀ (a : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)),
    ∀ u ∈ wulffPolyVerts a U, ‖u - a‖ ≤ (U.map fun t => |t.2.2|).sum
  | a, [], u, hu => by
    simp only [wulffPolyVerts, List.mem_singleton] at hu
    subst hu; simp
  | a, t :: U, u, hu => by
    simp only [wulffPolyVerts, List.mem_cons] at hu
    have hs : 0 ≤ (U.map fun t => |t.2.2|).sum := whq_sum_nonneg _ U fun _ _ => abs_nonneg _
    simp only [List.map_cons, List.sum_cons]
    rcases hu with rfl | hu
    · simp only [sub_self, norm_zero]; linarith [abs_nonneg t.2.2]
    · have ih := whq_poly_verts_near (a + t.2.2 • wulffPolyDir t.1) U u hu
      have hvec : ‖t.2.2 • wulffPolyDir t.1‖ ≤ |t.2.2| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (whq_dir_norm _)
      calc ‖u - a‖ = ‖(u - (a + t.2.2 • wulffPolyDir t.1)) + t.2.2 • wulffPolyDir t.1‖ := by
            congr 1; abel
        _ ≤ ‖u - (a + t.2.2 • wulffPolyDir t.1)‖ + ‖t.2.2 • wulffPolyDir t.1‖ := norm_add_le _ _
        _ ≤ _ := by linarith

theorem whq_hull_poly_near (a : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)) :
    ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts a U}, ‖q - a‖ ≤ (U.map fun t => |t.2.2|).sum := by
  intro q hq
  have hsub : convexHull ℝ {u | u ∈ wulffPolyVerts a U} ⊆
      Metric.closedBall a (U.map fun t => |t.2.2|).sum :=
    convexHull_min (fun u hu => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact whq_poly_verts_near a U u hu)
      (convex_closedBall _ _)
  have := hsub hq
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

/-- Vertices of a walk started at `v` lie within the total length of `v` (sup norm). -/
theorem whq_walk_verts_near : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
    ∀ u ∈ wulffWalkVerts v L, ‖u - v‖ ≤ (L.map fun e => e.2).sum
  | v, [], _, u, hu => by
    simp only [wulffWalkVerts, List.mem_singleton] at hu
    subst hu; simp
  | v, e :: L, hL, u, hu => by
    simp only [wulffWalkVerts, List.mem_cons] at hu
    have he : 0 ≤ e.2 := hL e (by simp)
    have hL' : ∀ f ∈ L, 0 ≤ f.2 := fun f hf => hL f (List.mem_cons_of_mem _ hf)
    have hs : 0 ≤ (L.map fun e => e.2).sum := whq_sum_nonneg _ L hL'
    simp only [List.map_cons, List.sum_cons]
    rcases hu with rfl | hu
    · simp only [sub_self, norm_zero]; linarith
    · have ih := whq_walk_verts_near (v + wulffWalkVec e) L hL' u hu
      have hvec : ‖wulffWalkVec e‖ ≤ e.2 := by
        simp only [wulffWalkVec]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
        exact mul_le_of_le_one_right he (whq_dir_norm _)
      calc ‖u - v‖ = ‖(u - (v + wulffWalkVec e)) + wulffWalkVec e‖ := by congr 1; abel
        _ ≤ ‖u - (v + wulffWalkVec e)‖ + ‖wulffWalkVec e‖ := norm_add_le _ _
        _ ≤ _ := by linarith

theorem whq_hull_walk_near (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (hL : ∀ e ∈ L, 0 ≤ e.2) :
    ∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L}, ‖k - v‖ ≤ (L.map fun e => e.2).sum := by
  intro k hk
  have hsub : convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆
      Metric.closedBall v (L.map fun e => e.2).sum :=
    convexHull_min (fun u hu => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact whq_walk_verts_near v L hL u hu)
      (convex_closedBall _ _)
  have := hsub hk
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

/-- The total length of a facet walk is at most the sum of its per-direction lengths. -/
theorem whq_len_sum (T : List (ℝ × ℝ × ℝ)) : ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
    (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
    (L.map fun e => e.2).sum ≤ (T.map fun t => wulffWalkLength L t.1).sum
  | [], _, _ => by simp [wulffWalkLength]
  | e :: L, hL, hdir => by
    have ih := whq_len_sum T L (fun f hf => hL f (List.mem_cons_of_mem _ hf))
      (fun f hf => hdir f (List.mem_cons_of_mem _ hf))
    have hsplit : (T.map fun t => wulffWalkLength (e :: L) t.1) =
        T.map (fun t => (if wulffPolyDir e.1 = wulffPolyDir t.1 then e.2 else 0) +
          wulffWalkLength L t.1) := by
      apply List.map_congr_left; intro t _; simp [wulffWalkLength]
    rw [hsplit, List.sum_map_add]
    obtain ⟨t0, ht0, hd0⟩ := hdir e (by simp)
    have he : 0 ≤ e.2 := hL e (by simp)
    have h1 : e.2 ≤ (T.map fun t => if wulffPolyDir e.1 = wulffPolyDir t.1 then e.2 else 0).sum := by
      have hnn : ∀ x ∈ T.map (fun t => if wulffPolyDir e.1 = wulffPolyDir t.1 then e.2 else 0),
          0 ≤ x := by
        intro x hx
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        split_ifs
        · exact he
        · exact le_rfl
      have := List.single_le_sum hnn _ (List.mem_map.2 ⟨t0, ht0, rfl⟩)
      simpa [hd0] using this
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem whq_walk_head (v : ℝ × ℝ) (L : List (ℝ × ℝ)) : v ∈ wulffWalkVerts v L := by
  cases L <;> simp [wulffWalkVerts]

theorem whq_poly_head (a : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)) : a ∈ wulffPolyVerts a U := by
  cases U <;> simp [wulffPolyVerts]

/-- Polynomial part of the small-deficit arithmetic of `wulff_walk_hull_stable_sqrt` (no square roots). -/
theorem whq_core_arith (n σ d₁ A B₁ C Qx δ B Qz lam η a : ℝ)
    (hn1 : 1 ≤ n) (hσ : 0 < σ) (hd₁ : d₁ = σ / 4) (hC : 0 < C)
    (hQA : Qx ≤ A) (hB₁def : B₁ = A * n + n ^ 2 * σ)
    (hσQ : σ ≤ Qx) (hδ0 : 0 ≤ δ) (hsmall : δ ≤ d₁)
    (hB1 : Qx - δ ≤ B) (hB2 : B ≤ Qx - δ + n * δ / 2) (hlam : lam = B / Qx)
    (h1 : C * η ^ 2 ≤ (Qx - δ + n * δ / 2) ^ 2 - Qz * Qx)
    (hfloor : Qx - δ - δ / 2 ≤ 2 * a) (hvol : 2 * a ≤ Qz) :
    0 < a ∧ |lam - 1| ≤ (n + 1) * δ / σ ∧ 0 ≤ lam ∧ lam ≤ n + 2 ∧
      η ^ 2 ≤ B₁ / C * δ ∧ η ^ 2 ≤ B₁ * d₁ / C ∧ 0 ≤ B₁ ∧
      (Qz / 2 - a) / a ≤ 2 * B₁ / σ ^ 2 * δ := by
  have hn0 : 0 ≤ n := by linarith
  have hd₁0 : 0 < d₁ := by rw [hd₁]; positivity
  have hQx : 0 < Qx := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hB₁ : 0 ≤ B₁ := by rw [hB₁def]; positivity
  have hlam1 : |lam - 1| ≤ (n + 1) * δ / σ := by
    have e : lam - 1 = (B - Qx) / Qx := by
      rw [hlam, eq_div_iff hQx.ne', sub_mul, div_mul_cancel₀ _ hQx.ne', one_mul]
    rw [e, abs_div, abs_of_pos hQx]
    have hBQ : |B - Qx| ≤ (n + 1) * δ := by
      rw [abs_le]; constructor <;> nlinarith
    calc |B - Qx| / Qx ≤ (n + 1) * δ / Qx := div_le_div_of_nonneg_right hBQ hQx.le
      _ ≤ (n + 1) * δ / σ :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) hδ0) hσ hσQ
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith) hQx.le
  have hlamle : lam ≤ n + 2 := by
    have e1 := (le_abs_self (lam - 1)).trans hlam1
    have e2 : (n + 1) * δ / σ ≤ (n + 1) * d₁ / σ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by linarith)) hσ.le
    have e3 : (n + 1) * d₁ / σ = (n + 1) / 4 := by rw [hd₁, div_eq_iff hσ.ne']; ring
    linarith
  have hFpos : 0 < Qx - δ - δ / 2 := by linarith
  have hapos : 0 < a := by linarith
  have hQzF : Qx - δ - δ / 2 ≤ Qz := by linarith
  have hkey : (Qx - δ + n * δ / 2) ^ 2 - (Qx - δ - δ / 2) * Qx ≤ B₁ * δ := by
    have e : (Qx - δ + n * δ / 2) ^ 2 - (Qx - δ - δ / 2) * Qx =
        Qx * δ * (n - 1 / 2) + (n / 2 - 1) ^ 2 * δ ^ 2 := by ring
    rw [e]
    have t0 : Qx * δ ≤ A * δ := mul_le_mul_of_nonneg_right hQA hδ0
    have t1 : Qx * δ * (n - 1 / 2) ≤ A * δ * n := by
      have u1 : Qx * δ * (n - 1 / 2) ≤ Qx * δ * n := by
        have := mul_nonneg hQx.le hδ0; nlinarith
      have u2 : Qx * δ * n ≤ A * δ * n := mul_le_mul_of_nonneg_right t0 hn0
      linarith
    have t2 : (n / 2 - 1) ^ 2 ≤ n ^ 2 := by nlinarith
    have t3 : δ ^ 2 ≤ σ * δ := by nlinarith
    have t4 : (n / 2 - 1) ^ 2 * δ ^ 2 ≤ n ^ 2 * (σ * δ) :=
      mul_le_mul t2 t3 (sq_nonneg _) (sq_nonneg _)
    rw [hB₁def]
    have e2 : (A * n + n ^ 2 * σ) * δ = A * δ * n + n ^ 2 * (σ * δ) := by ring
    rw [e2]; linarith
  have hCη : C * η ^ 2 ≤ B₁ * δ := by
    have : (Qx - δ - δ / 2) * Qx ≤ Qz * Qx := mul_le_mul_of_nonneg_right hQzF hQx.le
    linarith
  have hηsq : η ^ 2 ≤ B₁ / C * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]; linarith
  have hηsq₁ : η ^ 2 ≤ B₁ * d₁ / C := by
    have : B₁ / C * δ ≤ B₁ * d₁ / C := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hB₁) hC.le
    linarith
  have hratio : (Qz / 2 - a) / a ≤ (Qz - (Qx - δ - δ / 2)) / (Qx - δ - δ / 2) := by
    rw [div_le_div_iff₀ hapos hFpos]
    nlinarith
  have hQzQx : (Qz - (Qx - δ - δ / 2)) * Qx ≤ B₁ * δ := by
    have : 0 ≤ C * η ^ 2 := mul_nonneg hC.le (sq_nonneg _)
    have e : (Qz - (Qx - δ - δ / 2)) * Qx = Qz * Qx - (Qx - δ - δ / 2) * Qx := by ring
    rw [e]; linarith
  have hratio2 : (Qz - (Qx - δ - δ / 2)) / (Qx - δ - δ / 2) ≤ 2 * B₁ / σ ^ 2 * δ := by
    rw [div_le_iff₀ hFpos]
    have hBδ : 0 ≤ B₁ * δ := mul_nonneg hB₁ hδ0
    have hQzF' : (Qz - (Qx - δ - δ / 2)) * σ ≤ B₁ * δ := by
      rcases le_total (Qz - (Qx - δ - δ / 2)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hσQ h]
    have hu : B₁ / σ ^ 2 * σ ^ 2 = B₁ := div_mul_cancel₀ _ (by positivity)
    have hu0 : 0 ≤ B₁ / σ ^ 2 := div_nonneg hB₁ (sq_nonneg σ)
    have hA1 : (Qz - (Qx - δ - δ / 2)) * σ ≤ (B₁ / σ ^ 2 * σ * δ) * σ := by
      rw [show B₁ / σ ^ 2 * σ * δ * σ = B₁ / σ ^ 2 * σ ^ 2 * δ by ring, hu]; linarith
    have hA1' := le_of_mul_le_mul_right hA1 hσ
    rw [mul_div_assoc]
    nlinarith [mul_nonneg (mul_nonneg hu0 hδ0) (by linarith : (0 : ℝ) ≤ 2 * (Qx - δ - δ / 2) - σ)]
  exact ⟨hapos, hlam1, hlam0, hlamle, hηsq, hηsq₁, hB₁, hratio.trans hratio2⟩

/-- Arithmetic of the small-deficit case of `wulff_walk_hull_stable_sqrt`. -/
theorem whq_small_arith (n nM σ d₁ A B₁ C Z₀ k1 k2 k3 Qx S B Qz lam η Zs X a : ℝ)
    (hn1 : 1 ≤ n) (hnM0 : 0 ≤ nM) (hσ : 0 < σ) (hd₁ : d₁ = σ / 4) (hC : 0 < C)
    (hQA : Qx ≤ A) (hB₁def : B₁ = A * n + n ^ 2 * σ)
    (hZ₀def : Z₀ = Real.sqrt (B₁ * d₁ / C) + (n + 2) * nM)
    (hk1 : k1 = Real.sqrt (B₁ / C)) (hk2 : k2 = (n + 1) * nM * Real.sqrt d₁ / σ)
    (hk3 : k3 = 4 * Z₀ * Real.sqrt (2 * B₁ / σ ^ 2))
    (hσQ : σ ≤ Qx) (hle : S ≤ Qx) (hsmall : Qx - S ≤ d₁)
    (hB1 : S ≤ B) (hB2 : B ≤ S + n * (Qx - S) / 2) (hlam : lam = B / Qx)
    (h1 : C * η ^ 2 ≤ (S + n * (Qx - S) / 2) ^ 2 - Qz * Qx)
    (hfloor : S - (Qx - S) / 2 ≤ 2 * a) (hvol : 2 * a ≤ Qz)
    (hZs : Zs ≤ η + lam * X) (hZs0 : 0 ≤ Zs) (hX0 : 0 ≤ X) (hX : X ≤ nM) :
    0 < a ∧ |lam - 1| * nM ≤ k2 * Real.sqrt (Qx - S) ∧ η ≤ k1 * Real.sqrt (Qx - S) ∧
      2 * (2 * Zs) * Real.sqrt ((Qz / 2 - a) / a) ≤ k3 * Real.sqrt (Qx - S) := by
  have e : Qx - (Qx - S) = S := by ring
  obtain ⟨hapos, hlam1, hlam0, hlamle, hηsq, hηsq₁, hB₁, hratio⟩ :=
    whq_core_arith n σ d₁ A B₁ C Qx (Qx - S) B Qz lam η a hn1 hσ hd₁ hC hQA hB₁def hσQ
      (by linarith only [hle]) hsmall (by rw [e]; exact hB1) (by rw [e]; exact hB2) hlam
      (by rw [e]; exact h1) (by rw [e]; exact hfloor) hvol
  clear hB1 hB2 h1 hfloor e
  generalize hδg : Qx - S = δ at *
  have hδ0 : 0 ≤ δ := by rw [← hδg]; linarith only [hle]
  have hn0 : 0 ≤ n := by linarith only [hn1]
  have hsd : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
  have hηle : η ≤ k1 * Real.sqrt δ := by
    rw [hk1, ← Real.sqrt_mul (div_nonneg hB₁ hC.le)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hηsq)
  have hηle₁ : η ≤ Real.sqrt (B₁ * d₁ / C) := (le_abs_self _).trans (Real.abs_le_sqrt hηsq₁)
  have hZsle : Zs ≤ Z₀ := by
    have e5 : lam * X ≤ (n + 2) * nM := mul_le_mul hlamle hX hX0 (by linarith only [hn1])
    rw [hZ₀def]; linarith only [hZs, e5, hηle₁]
  have hZ₀ : 0 ≤ Z₀ := hZs0.trans hZsle
  have hsqrt : Real.sqrt ((Qz / 2 - a) / a) ≤ Real.sqrt (2 * B₁ / σ ^ 2) * Real.sqrt δ := by
    rw [← Real.sqrt_mul (div_nonneg (by linarith only [hB₁]) (sq_nonneg σ))]
    exact Real.sqrt_le_sqrt hratio
  have hδs : δ ≤ Real.sqrt d₁ * Real.sqrt δ := by
    have e1 : Real.sqrt δ ≤ Real.sqrt d₁ := Real.sqrt_le_sqrt hsmall
    have e2 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
    calc δ = Real.sqrt δ * Real.sqrt δ := e2
      _ ≤ Real.sqrt d₁ * Real.sqrt δ := mul_le_mul_of_nonneg_right e1 hsd
  refine ⟨hapos, ?_, hηle, ?_⟩
  · calc |lam - 1| * nM ≤ (n + 1) * δ / σ * nM := mul_le_mul_of_nonneg_right hlam1 hnM0
      _ = (n + 1) * nM / σ * δ := by ring
      _ ≤ (n + 1) * nM / σ * (Real.sqrt d₁ * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hδs
            (div_nonneg (mul_nonneg (by linarith only [hn0]) hnM0) hσ.le)
      _ = k2 * Real.sqrt δ := by rw [hk2]; ring
  · rw [hk3]
    have h4 := mul_le_mul hZsle hsqrt (Real.sqrt_nonneg _) hZ₀
    calc 2 * (2 * Zs) * Real.sqrt ((Qz / 2 - a) / a)
        = 4 * (Zs * Real.sqrt ((Qz / 2 - a) / a)) := by ring
      _ ≤ 4 * (Z₀ * (Real.sqrt (2 * B₁ / σ ^ 2) * Real.sqrt δ)) := by
          linarith only [h4]
      _ = 4 * Z₀ * Real.sqrt (2 * B₁ / σ ^ 2) * Real.sqrt δ := by ring

/-- **Run-free Wulff hull stability with a square-root rate (`wulff_walk_hull_stable_sqrt`).** For admissible angles
`φs`, a box bound `M` and a floor `σ > 0` there is `K₀ > 0` such that for every facet list `T` on
`φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ` and every closed facet walk `L` with lengths `x` (hypotheses of
`wulff_walk_area_le`; no bound on the number of edges or runs, no lower bound on `S(L)`, no condition
`Q(x) < 3S(L)`), the vertex hull `K` of `L` and a translate `c + R(L)` of its convex rearrangement
(started at any `v'`) are within Hausdorff distance `K₀ √(Q(x) − S(L))` (sup norm). -/
theorem wulff_walk_hull_stable_sqrt (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      ∃ c : ℝ × ℝ,
        (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ‖k - (c + q)‖ ≤ K₀ * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
              wulffPolyShoelace v (wulffWalkEdges L))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
          ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ‖k - (c + q)‖ ≤ K₀ * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
              wulffPolyShoelace v (wulffWalkEdges L))) := by
  obtain ⟨C, hC, h59⟩ := wulff_walk_circumscribed_near_rearrangement_uniform φs hA M σ hσ
  have hn1' : (1 : ℝ) ≤ (φs.length : ℝ) := by
    rcases φs with _ | ⟨a, l⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp
  obtain ⟨n, hn⟩ : ∃ x : ℝ, x = (φs.length : ℝ) := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := hn ▸ hn1'
  obtain ⟨M', hM'⟩ : ∃ x : ℝ, x = max M 0 := ⟨_, rfl⟩
  have hMM' : M ≤ M' := hM' ▸ le_max_left _ _
  have hM'0 : 0 ≤ M' := hM' ▸ le_max_right _ _
  have hn0 : 0 ≤ n := by linarith
  obtain ⟨nM, hnM⟩ : ∃ x : ℝ, x = n * M' := ⟨_, rfl⟩
  have hnM0 : 0 ≤ nM := hnM ▸ mul_nonneg hn0 hM'0
  obtain ⟨d₁, hd₁⟩ : ∃ x : ℝ, x = σ / 4 := ⟨_, rfl⟩
  have hd₁0 : 0 < d₁ := by rw [hd₁]; positivity
  obtain ⟨A, hAdef⟩ : ∃ x : ℝ, x = 2 * nM ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨B₁, hB₁def⟩ : ∃ x : ℝ, x = A * n + n ^ 2 * σ := ⟨_, rfl⟩
  have hB₁ : 0 ≤ B₁ := by rw [hB₁def]; positivity
  obtain ⟨Z₀, hZ₀def⟩ : ∃ x : ℝ, x = Real.sqrt (B₁ * d₁ / C) + (n + 2) * nM := ⟨_, rfl⟩
  have hZ₀ : 0 ≤ Z₀ := by
    rw [hZ₀def]; exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hnM0)
  have hsd₁ : 0 < Real.sqrt d₁ := Real.sqrt_pos.2 hd₁0
  obtain ⟨k1, hk1⟩ : ∃ x : ℝ, x = Real.sqrt (B₁ / C) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ x : ℝ, x = (n + 1) * nM * Real.sqrt d₁ / σ := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ x : ℝ, x = 4 * Z₀ * Real.sqrt (2 * B₁ / σ ^ 2) := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ x : ℝ, x = nM / Real.sqrt d₁ := ⟨_, rfl⟩
  have hk1' : 0 ≤ k1 := hk1 ▸ Real.sqrt_nonneg _
  have hk2' : 0 ≤ k2 := by
    rw [hk2]; exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hnM0) hsd₁.le) hσ.le
  have hk3' : 0 ≤ k3 := by
    rw [hk3]; exact mul_nonneg (mul_nonneg (by norm_num) hZ₀) (Real.sqrt_nonneg _)
  have hk4' : 0 ≤ k4 := by rw [hk4]; exact div_nonneg hnM0 hsd₁.le
  refine ⟨k1 + k2 + k3 + k4 + 1, by linarith, ?_⟩
  intro T hT hM hσQ v v' L hL hdir hlen hclosed
  have hA' : WulffPolyAngles (T.map Prod.fst) := hT ▸ hA
  have hTlen : (T.length : ℝ) = n := by rw [hn, ← hT, List.length_map]
  obtain ⟨hX, hle⟩ := wulff_walk_area_le v v T L hA' hL hdir hlen hclosed
  rw [wulffPolyShoelace_eq_mixed v T hX] at hle
  -- sizes
  have hxsum : (T.map fun t => |t.2.1|).sum ≤ nM := by
    have := whq_sum_le_card (fun t : ℝ × ℝ × ℝ => |t.2.1|) M' T
      (fun t ht => (hM t ht).trans hMM')
    rw [hTlen, ← hnM] at this; exact this
  have hxs0 : 0 ≤ (T.map fun t => |t.2.1|).sum := whq_sum_nonneg _ T fun _ _ => abs_nonneg _
  have hRnear : ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
      ‖q - v'‖ ≤ nM := by
    intro q hq
    have h := whq_hull_poly_near v' (wulffPolyDiagX T) q hq
    have e : ((wulffPolyDiagX T).map fun t => |t.2.2|) = T.map fun t => |t.2.1| := by
      simp [wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e] at h; linarith
  have hxle : (T.map fun t => t.2.1).sum ≤ nM := by
    have h3 := whq_sum_le (fun t : ℝ × ℝ × ℝ => t.2.1) (fun t => |t.2.1|) T
      (fun t _ => le_abs_self _)
    linarith
  have hKnear : ∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L}, ‖k - v‖ ≤ nM := by
    intro k hk
    have h := whq_hull_walk_near v L hL k hk
    have h2 := whq_len_sum T L hL hdir
    have e : (T.map fun t => wulffWalkLength L t.1) = T.map fun t => t.2.1 :=
      List.map_congr_left fun t ht => hlen t ht
    rw [e] at h2
    linarith
  by_cases hsmall : wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L) ≤ d₁
  · -- small deficit: the circumscribed polygon, the hull floor and the area gap
    have hQx : 0 < wulffPolyMixed (wulffPolyDiagX T) := by linarith
    have hS : 0 < wulffPolyShoelace v (wulffWalkEdges L) := by linarith
    have hfloor := wulff_walk_hull_floor v T L hA' hL hdir hlen hclosed hQx
    obtain ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hBE, hH⟩ :=
      h59 T hT hM hσQ v v' L hL hdir hlen hclosed hS
    have hgap := wulff_walk_hull_energy_gap_facets v v T L hA' hL hdir hlen hclosed
    rw [wulffPolyShoelace_eq_mixed v T hX, hTlen, ← hBE] at hgap
    obtain ⟨h1, h2, h3⟩ := hH _ _ rfl rfl
    rw [hTlen] at h1
    have hQA : wulffPolyMixed (wulffPolyDiagX T) ≤ A := by
      have h := whq_mixed_abs (wulffPolyDiagX T)
      have e1 : ((wulffPolyDiagX T).map fun t => |t.2.1|) = T.map fun t => |t.2.1| := by
        simp [wulffPolyDiagX, List.map_map, Function.comp_def]
      have e2 : ((wulffPolyDiagX T).map fun t => |t.2.2|) = T.map fun t => |t.2.1| := by
        simp [wulffPolyDiagX, List.map_map, Function.comp_def]
      rw [e1, e2] at h
      have h' := (le_abs_self _).trans h
      have hsq : (T.map fun t => |t.2.1|).sum * (T.map fun t => |t.2.1|).sum ≤ nM * nM :=
        mul_le_mul hxsum hxsum hxs0 hnM0
      rw [hAdef]; nlinarith
    have hZx' : (Z.map fun t => t.2.1) = T.map fun t => t.2.1 := by
      have := congrArg (List.map Prod.snd) hZx
      simpa [List.map_map, Function.comp_def] using this
    have hx0 : 0 ≤ (T.map fun t => t.2.1).sum := by
      rw [← hZx']
      exact whq_sum_nonneg _ Z fun t ht => by
        have : (t.1, t.2.1) ∈ T.map (fun t => (t.1, t.2.1)) := by
          rw [← hZx]; exact List.mem_map.2 ⟨t, ht, rfl⟩
        obtain ⟨s, hs, hst⟩ := List.mem_map.1 this
        simp only [Prod.mk.injEq] at hst
        rw [← hst.2, ← hlen s hs]
        exact whq_sum_nonneg _ L fun e he => by
          split_ifs
          · exact hL e he
          · exact le_rfl
    have hZsraw : ∀ lam' : ℝ, (Z.map fun t => t.2.2).sum ≤
        (Z.map fun t => |t.2.2 - lam' * t.2.1|).sum + lam' * (T.map fun t => t.2.1).sum := by
      intro lam'
      have h1' := whq_sum_le (fun t : ℝ × ℝ × ℝ => t.2.2)
        (fun t => |t.2.2 - lam' * t.2.1| + lam' * t.2.1) Z (fun t _ => by
          have := le_abs_self (t.2.2 - lam' * t.2.1); linarith)
      rw [List.sum_map_add, List.sum_map_mul_left, hZx'] at h1'
      exact h1'
    have hZs0 : 0 ≤ (Z.map fun t => t.2.2).sum := whq_sum_nonneg _ Z hzZ
    obtain ⟨hKpos, hs1, hs2, hs3⟩ := whq_small_arith n nM σ d₁ A B₁ C Z₀ k1 k2 k3 _ _ _ _ _ _ _ _ _
      hn1 hnM0 hσ hd₁ hC hQA hB₁def hZ₀def hk1 hk2 hk3 hσQ hle hsmall hgap.1 hgap.2 rfl h1
      hfloor hvol (hZsraw _) hZs0 hx0 hxle
    -- area gap for `K ⊆ P`
    have hKc : IsCompact (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) :=
      (List.finite_toSet (wulffWalkVerts v L)).isCompact_convexHull ℝ
    have hD : ∀ a ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
        ∀ b ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
        ‖a - b‖ ≤ 2 * (Z.map fun t => t.2.2).sum := by
      intro a ha b hb
      have hzabs : (Z.map fun t => |t.2.2|) = Z.map fun t => t.2.2 :=
        List.map_congr_left fun t ht => abs_of_nonneg (hzZ t ht)
      have e1 := whq_hull_poly_near w Z a ha
      have e2 := whq_hull_poly_near w Z b hb
      rw [hzabs] at e1 e2
      calc ‖a - b‖ = ‖(a - w) - (b - w)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖a - w‖ + ‖b - w‖ := norm_sub_le _ _
        _ ≤ _ := by linarith only [e1, e2]
    have hAZ : WulffPolyAngles (Z.map Prod.fst) := by
      have : Z.map Prod.fst = T.map Prod.fst := by
        have := congrArg (List.map Prod.fst) hZx
        simpa [List.map_map, Function.comp_def] using this
      rw [this]; exact hA'
    have hQz0 : 0 < wulffPolyShoelace w (wulffPolyEdgesY Z) := by linarith only [hKpos, hvol]
    have hvolP : (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w Z})).toReal =
        wulffPolyShoelace w (wulffPolyEdgesY Z) / 2 := by
      rw [wulff_polygon_volume_eq w Z hAZ hzZ hYZ hQz0,
        ENNReal.toReal_ofReal (by linarith only [hQz0])]
    have hdecomp : ∀ (lam : ℝ) (q : ℝ × ℝ),
        (w - lam • v') + lam • q = ((w - v') + q) + (lam - 1) • (q - v') := by
      intro lam q
      rw [sub_smul, smul_sub, smul_sub, one_smul, one_smul]; abel
    have hsδ := Real.sqrt_nonneg (wulffPolyMixed (wulffPolyDiagX T) -
      wulffPolyShoelace v (wulffWalkEdges L))
    have hshift : ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
        ‖(wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) - 1) • (q - v')‖ ≤
          k2 * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
            wulffPolyShoelace v (wulffWalkEdges L)) := by
      intro q hq
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hRnear q hq) (abs_nonneg _)).trans hs1
    have hK12 : (k1 + k2) * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
        wulffPolyShoelace v (wulffWalkEdges L)) ≤ (k1 + k2 + k3 + k4 + 1) *
        Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hk3', hk4']) hsδ
    have hK123 : (k1 + k2 + k3) * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
        wulffPolyShoelace v (wulffWalkEdges L)) ≤ (k1 + k2 + k3 + k4 + 1) *
        Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hk4']) hsδ
    refine ⟨w - v', fun k hk => ?_, fun q hq => ?_⟩
    · obtain ⟨q, hq, hkq⟩ := h2 k (hKsub hk)
      refine ⟨q, hq, ?_⟩
      have hs := hshift q hq
      rw [hdecomp] at hkq
      refine le_trans ?_ hK12
      calc ‖k - ((w - v') + q)‖ = ‖(k - (((w - v') + q) +
            (wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) - 1) • (q - v'))) +
            (wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) - 1) • (q - v')‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (hkq.trans hs2) hs
        _ = _ := by ring
    · obtain ⟨p, hp, hpq⟩ := h3 q hq
      obtain ⟨k, hk, hpk⟩ := convex_hausdorff_of_area_gap _ _ hKc (convex_convexHull ℝ _)
        (convex_convexHull ℝ _) hKsub _ hD hKpos p hp
      rw [hvolP] at hpk
      refine ⟨k, hk, ?_⟩
      have hs := hshift q hq
      rw [hdecomp] at hpq
      refine le_trans ?_ hK123
      have hpk' := hpk.trans hs3
      have hpq' := hpq.trans hs2
      calc ‖k - ((w - v') + q)‖ = ‖((p - (((w - v') + q) +
            (wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) - 1) • (q - v'))) - (p - k)) +
            (wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) - 1) • (q - v')‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add hpq' hpk') hs
        _ = _ := by ring
  · -- large deficit: the diameter bound
    push Not at hsmall
    have hsδ := Real.sqrt_nonneg (wulffPolyMixed (wulffPolyDiagX T) -
      wulffPolyShoelace v (wulffWalkEdges L))
    have hbig : nM ≤ (k1 + k2 + k3 + k4 + 1) * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
        wulffPolyShoelace v (wulffWalkEdges L)) := by
      have h1 : Real.sqrt d₁ ≤ Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
          wulffPolyShoelace v (wulffWalkEdges L)) := Real.sqrt_le_sqrt hsmall.le
      have h2 : nM ≤ k4 * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
          wulffPolyShoelace v (wulffWalkEdges L)) := by
        rw [hk4, div_mul_eq_mul_div, le_div_iff₀ hsd₁]
        exact mul_le_mul_of_nonneg_left h1 hnM0
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith only [hk1', hk2', hk3']) hsδ)
    refine ⟨v - v', fun k hk => ⟨v', subset_convexHull ℝ _ (whq_poly_head v' _), ?_⟩,
      fun q hq => ⟨v, subset_convexHull ℝ _ (whq_walk_head v L), ?_⟩⟩
    · rw [sub_add_cancel]; exact (hKnear k hk).trans hbig
    · rw [show v - (v - v' + q) = -(q - v') by abel, norm_neg]; exact (hRnear q hq).trans hbig


/-! ### Part B: walks with arbitrary edge directions

Copies of round 3's private cone helpers (`gw_*`, merge at placement), then the facet reduction
with vertex tracking. -/

theorem whq_ysum_nil : wulffPolyYSum [] = 0 := by simp [wulffPolyYSum]

theorem whq_ysum_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (t :: T) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum T := by
  simp [wulffPolyYSum]

theorem whq_ysum_append (L₁ L₂ : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (L₁ ++ L₂) = wulffPolyYSum L₁ + wulffPolyYSum L₂ := by
  simp [wulffPolyYSum]

theorem whq_cross_dir (a b : ℝ) :
    wulffPolyCross (wulffPolyDir a) (wulffPolyDir b) = sin (b - a) := by
  simp only [wulffPolyCross, wulffPolyDir, sin_sub]
  ring

theorem whq_cross_comb (u p q : ℝ × ℝ) (α β : ℝ) :
    wulffPolyCross u (α • p + β • q) = α * wulffPolyCross u p + β * wulffPolyCross u q := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem whq_cross_comb_left (p q d : ℝ × ℝ) (α β : ℝ) :
    wulffPolyCross (α • p + β • q) d = α * wulffPolyCross p d + β * wulffPolyCross q d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem whq_cross_smul (a b : ℝ) (p q : ℝ × ℝ) :
    wulffPolyCross (a • p) (b • q) = a * b * wulffPolyCross p q := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem whq_cross_self_smul (u d : ℝ × ℝ) (c : ℝ) :
    wulffPolyCross (u + c • d) d = wulffPolyCross u d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem whq_shoelace_split (v p q : ℝ × ℝ) :
    wulffPolyCross v (v + (p + q)) + wulffPolyCross p q =
      wulffPolyCross v (v + p) + wulffPolyCross (v + p) (v + (p + q)) := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
  ring

theorem whq_cone_trig {a b θ : ℝ} (hab : a < b) (hba : b - a < π) (haθ : a ≤ θ)
    (hθb : θ ≤ b) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ wulffPolyDir θ = α • wulffPolyDir a + β • wulffPolyDir b := by
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hba
  refine ⟨sin (b - θ) / sin (b - a), sin (θ - a) / sin (b - a),
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs.le,
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs.le, ?_⟩
  have h1 : sin (b - a) * cos θ = sin (b - θ) * cos a + sin (θ - a) * cos b := by
    simp only [sin_sub]; ring
  have h2 : sin (b - a) * sin θ = sin (b - θ) * sin a + sin (θ - a) * sin b := by
    simp only [sin_sub]; ring
  simp only [wulffPolyDir, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs.ne']
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs.ne']
    linarith

theorem whq_verts_mem : ∀ (w : ℝ × ℝ) (P Q : List (ℝ × ℝ × ℝ)),
    w + wulffPolyYSum P ∈ wulffPolyVerts w (P ++ Q)
  | w, [], [] => by simp [wulffPolyVerts, whq_ysum_nil]
  | w, [], t :: Q => by simp [wulffPolyVerts, whq_ysum_nil]
  | w, p :: P, Q => by
    have := whq_verts_mem (w + p.2.2 • wulffPolyDir p.1) P Q
    rw [whq_ysum_cons, ← add_assoc]
    simp only [List.cons_append, wulffPolyVerts, List.mem_cons]
    exact Or.inr this

theorem whq_bracket (θ : ℝ) : ∀ (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    WulffPolyGaps ((t :: T).map Prod.fst) → t.1 ≤ θ →
    θ < wulffPolyLast t.1 (T.map Prod.fst) →
    ∃ P Q a b, t :: T = P ++ a :: b :: Q ∧ a.1 ≤ θ ∧ θ ≤ b.1 ∧ a.1 < b.1 ∧ b.1 - a.1 < π
  | t, [], _, h1, h2 => by
    simp only [List.map_nil, wulffPolyLast] at h2; linarith
  | t, s :: T, hg, h1, h2 => by
    simp only [List.map_cons] at hg
    obtain ⟨⟨hts, hts'⟩, hg'⟩ := hg
    by_cases hs : θ ≤ s.1
    · exact ⟨[], T, t, s, rfl, h1, hs, hts, hts'⟩
    · obtain ⟨P, Q, a, b, hPQ, ha, hb, hab, hab'⟩ :=
        whq_bracket θ s T (by simpa only [List.map_cons] using hg') (le_of_not_ge hs) h2
      exact ⟨t :: P, Q, a, b, by rw [hPQ]; rfl, ha, hb, hab, hab'⟩

theorem whq_last : ∀ (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    ∃ P l, t :: T = P ++ [l] ∧ l.1 = wulffPolyLast t.1 (T.map Prod.fst)
  | t, [] => ⟨[], t, rfl, rfl⟩
  | t, s :: T => by
    obtain ⟨P, l, h, hl⟩ := whq_last s T
    exact ⟨t :: P, l, by rw [h]; rfl, hl⟩

/-- Round 3's cone lemma (`gw_cone`) with a strictly positive cross product of the two facet
directions. -/
theorem whq_cone (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hY : wulffPolyYSum T = 0) (ψ : ℝ) :
    ∃ (ta tb : ℝ × ℝ × ℝ) (Pa Qa Pb Qb : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ) (α β : ℝ),
      T = Pa ++ ta :: Qa ∧ T = Pb ++ tb :: Qb ∧ v ∈ wulffPolyVerts w T ∧
      wulffPolyCross v (wulffPolyDir ta.1) =
        wulffPolyCross (w + wulffPolyYSum Pa) (wulffPolyDir ta.1) ∧
      wulffPolyCross v (wulffPolyDir tb.1) =
        wulffPolyCross (w + wulffPolyYSum Pb) (wulffPolyDir tb.1) ∧
      0 ≤ α ∧ 0 ≤ β ∧ wulffPolyDir ψ = α • wulffPolyDir ta.1 + β • wulffPolyDir tb.1 ∧
      0 < wulffPolyCross (wulffPolyDir ta.1) (wulffPolyDir tb.1) := by
  obtain ⟨t0, T0, rfl⟩ : ∃ t0 T0, T = t0 :: T0 := by
    rcases T with _ | ⟨t0, T0⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · exact ⟨t0, T0, rfl⟩
  have hA' := hA
  simp only [List.map_cons, WulffPolyAngles] at hA'
  obtain ⟨hg, hspan1, hspan2⟩ := hA'
  set θ := toIcoMod two_pi_pos t0.1 ψ with hθ
  have hθmem := toIcoMod_mem_Ico two_pi_pos t0.1 ψ
  rw [← hθ] at hθmem
  have hdirθ : wulffPolyDir θ = wulffPolyDir ψ := by
    rw [hθ, ← self_sub_toIcoDiv_zsmul two_pi_pos t0.1 ψ, zsmul_eq_mul]
    simp only [wulffPolyDir, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  by_cases hcase : θ < wulffPolyLast t0.1 (T0.map Prod.fst)
  · obtain ⟨P, Q, a, b, hPQ, ha, hb, hab, hab'⟩ :=
      whq_bracket θ t0 T0 (by simpa only [List.map_cons] using hg) hθmem.1 hcase
    obtain ⟨α, β, hα, hβ, hdec⟩ := whq_cone_trig hab hab' ha hb
    refine ⟨a, b, P, b :: Q, P ++ [a], Q, w + wulffPolyYSum (P ++ [a]), α, β, hPQ,
      by rw [hPQ]; simp, ?_, ?_, rfl, hα, hβ, by rw [← hdirθ, hdec], ?_⟩
    · rw [hPQ, show P ++ a :: b :: Q = (P ++ [a]) ++ b :: Q by simp]
      exact whq_verts_mem w _ _
    · rw [whq_ysum_append, whq_ysum_cons, whq_ysum_nil, add_zero, ← add_assoc, whq_cross_self_smul]
    · rw [whq_cross_dir]; exact sin_pos_of_pos_of_lt_pi (by linarith) hab'
  · push Not at hcase
    obtain ⟨P, l, hPl, hl⟩ := whq_last t0 T0
    have hgap1 : 0 < t0.1 + 2 * π - l.1 := by rw [hl]; linarith
    have hgap2 : t0.1 + 2 * π - l.1 < π := by rw [hl]; linarith
    obtain ⟨α, β, hα, hβ, hdec⟩ :=
      whq_cone_trig (a := l.1) (b := t0.1 + 2 * π) (θ := θ) (by linarith) (by linarith)
        (by rw [hl]; exact hcase) hθmem.2.le
    have hd0 : wulffPolyDir (t0.1 + 2 * π) = wulffPolyDir t0.1 := by
      simp only [wulffPolyDir, cos_add_two_pi, sin_add_two_pi]
    refine ⟨l, t0, P, [], [], T0, w, α, β, hPl, rfl, ?_, ?_, ?_, hα, hβ, ?_, ?_⟩
    · cases T0 <;> simp [wulffPolyVerts]
    · have hsum : wulffPolyYSum P + l.2.2 • wulffPolyDir l.1 = 0 := by
        rw [← hY, hPl, whq_ysum_append, whq_ysum_cons, whq_ysum_nil, add_zero]
      have hw : w = w + wulffPolyYSum P + l.2.2 • wulffPolyDir l.1 := by
        rw [add_assoc, hsum, add_zero]
      conv_lhs => rw [hw]
      rw [whq_cross_self_smul]
    · rw [whq_ysum_nil, add_zero]
    · rw [← hdirθ, hdec, hd0]
    · rw [← hd0, whq_cross_dir]; exact sin_pos_of_pos_of_lt_pi hgap1 hgap2

theorem whq_le_foldr (a : ℝ) : ∀ l : List ℝ, ∀ x ∈ l, x ≤ l.foldr max a
  | [], x, hx => absurd hx (by simp)
  | y :: l, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (whq_le_foldr a l x hx) (le_max_right _ _)

/-- Every vertex lies below the support function. -/
theorem whq_vert_le_support (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) (u : ℝ × ℝ)
    (hu : u ∈ wulffPolyVerts w T) :
    wulffPolyCross u (wulffPolyDir ψ) ≤ wulffSupportFn w T ψ :=
  whq_le_foldr _ _ _ (List.mem_map_of_mem hu)

/-- A positive lower bound for `f` on a finite list where `f` is positive. -/
theorem whq_min_pos {α : Type*} (f : α → ℝ) : ∀ l : List α, (∀ a ∈ l, 0 < f a) →
    ∃ m : ℝ, 0 < m ∧ ∀ a ∈ l, m ≤ f a
  | [], _ => ⟨1, one_pos, by simp⟩
  | a :: l, h => by
    obtain ⟨m, hm, hml⟩ := whq_min_pos f l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨min (f a) m, lt_min (h a (by simp)) hm, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hml b hb)

/-- A uniform positive lower bound for the positive cross products of facet directions. -/
theorem whq_kappa (T : List (ℝ × ℝ × ℝ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a ∈ T, ∀ b ∈ T,
      0 < wulffPolyCross (wulffPolyDir a.1) (wulffPolyDir b.1) →
        κ ≤ wulffPolyCross (wulffPolyDir a.1) (wulffPolyDir b.1) := by
  obtain ⟨m, hm, hml⟩ := whq_min_pos
    (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      if 0 < wulffPolyCross (wulffPolyDir p.1.1) (wulffPolyDir p.2.1) then
        wulffPolyCross (wulffPolyDir p.1.1) (wulffPolyDir p.2.1) else 1)
    (T ×ˢ T) (fun p _ => by split_ifs with h; exacts [h, one_pos])
  refine ⟨m, hm, fun a ha b hb hab => ?_⟩
  have := hml (a, b) (List.mem_product.2 ⟨ha, hb⟩)
  simpa [hab] using this

/-- **Facet reduction with vertex tracking.** Round 3's facet reduction (`wulff_walk_facet_reduction`), keeping the
vertices: every vertex of the walk is a vertex of the reduced walk, and every vertex of the
reduced walk is within `√(gain/κ)` of a vertex of the walk, where `gain ≥ 0` is the increase of the
shoelace sum; the anisotropic energy is unchanged. -/
theorem whq_facet_reduce (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (κ : ℝ) (hκ0 : 0 < κ)
    (hκ : ∀ a ∈ T, ∀ b ∈ T, 0 < wulffPolyCross (wulffPolyDir a.1) (wulffPolyDir b.1) →
      κ ≤ wulffPolyCross (wulffPolyDir a.1) (wulffPolyDir b.1)) :
    ∀ (L : List (ℝ × ℝ)) (v : ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      ∃ L' : List (ℝ × ℝ), (∀ e ∈ L', ∃ t ∈ T, e.1 = t.1) ∧ (∀ e ∈ L', 0 ≤ e.2) ∧
        wulffWalkSum L' = wulffWalkSum L ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffWalkEdges L') ∧
        wulffWalkCrystEnergy w T L' = wulffWalkCrystEnergy w T L ∧
        (∀ u ∈ wulffWalkVerts v L, u ∈ wulffWalkVerts v L') ∧
        (∀ u ∈ wulffWalkVerts v L', ∃ p ∈ wulffWalkVerts v L,
          κ * ‖u - p‖ ^ 2 ≤
            wulffPolyShoelace v (wulffWalkEdges L') - wulffPolyShoelace v (wulffWalkEdges L))
  | [], v, _ => ⟨[], by simp, by simp, rfl, le_rfl, rfl, fun u hu => hu,
      fun u hu => ⟨u, hu, by simp⟩⟩
  | e :: L, v, hL => by
    obtain ⟨ta, tb, Pa, Qa, Pb, Qb, u, α, β, hTa, hTb, hu, hua, hub, hα, hβ, hdec, hcr⟩ :=
      whq_cone w T hA hY e.1
    have he : 0 ≤ e.2 := hL e (by simp)
    obtain ⟨L1, hdir1, hnn1, hsum1, hsh1, hen1, hsub1, hnear1⟩ :=
      whq_facet_reduce w T hA hy hY κ hκ0 hκ L (v + wulffWalkVec e)
        (fun f hf => hL f (List.mem_cons_of_mem _ hf))
    set r1 : ℝ × ℝ := (ta.1, α * e.2) with hr1
    set r2 : ℝ × ℝ := (tb.1, β * e.2) with hr2
    have hvec : wulffWalkVec r1 + wulffWalkVec r2 = wulffWalkVec e := by
      simp only [wulffWalkVec, r1, r2]
      rw [hdec, smul_add, smul_smul, smul_smul, mul_comm α, mul_comm β]
    have hta : ta ∈ T := by rw [hTa]; simp
    have htb : tb ∈ T := by rw [hTb]; simp
    -- support function values
    have hfa : wulffSupportFn w T ta.1 = wulffPolyCross u (wulffPolyDir ta.1) := by
      rw [hua]; exact wulff_support_fn_facet w T hA hy hY Pa Qa ta hTa
    have hfb : wulffSupportFn w T tb.1 = wulffPolyCross u (wulffPolyDir tb.1) := by
      rw [hub]; exact wulff_support_fn_facet w T hA hy hY Pb Qb tb hTb
    have hsupp : wulffSupportFn w T e.1 = wulffPolyCross u (wulffPolyDir e.1) := by
      refine wulff_support_fn_eq w T e.1 u hu (fun x hx => ?_)
      rw [hdec, whq_cross_comb, whq_cross_comb]
      have h1 := whq_vert_le_support w T ta.1 x hx
      have h2 := whq_vert_le_support w T tb.1 x hx
      rw [hfa] at h1; rw [hfb] at h2
      nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]
    -- the triangle gain
    have hgain : wulffPolyCross (wulffWalkVec r1) (wulffWalkVec r2) =
        (α * e.2) * (β * e.2) * wulffPolyCross (wulffPolyDir ta.1) (wulffPolyDir tb.1) := by
      simp only [wulffWalkVec, r1, r2]; rw [whq_cross_smul]
    have hgain0 : 0 ≤ wulffPolyCross (wulffWalkVec r1) (wulffWalkVec r2) := by
      rw [hgain]; exact mul_nonneg (mul_nonneg (mul_nonneg hα he) (mul_nonneg hβ he)) hcr.le
    have hE : ∀ (x : ℝ × ℝ) (M : List (ℝ × ℝ)),
        wulffWalkEdges (x :: M) = wulffWalkVec x :: wulffWalkEdges M := fun _ _ => rfl
    have hshe : wulffPolyShoelace v (wulffWalkEdges (r1 :: r2 :: L1)) -
        wulffPolyShoelace v (wulffWalkEdges (e :: L)) =
        wulffPolyCross (wulffWalkVec r1) (wulffWalkVec r2) +
          (wulffPolyShoelace (v + wulffWalkVec e) (wulffWalkEdges L1) -
            wulffPolyShoelace (v + wulffWalkVec e) (wulffWalkEdges L)) := by
      rw [hE, hE, hE, wulffPolyShoelace, wulffPolyShoelace, wulffPolyShoelace,
        add_assoc v (wulffWalkVec r1) (wulffWalkVec r2), hvec]
      have hsplit := whq_shoelace_split v (wulffWalkVec r1) (wulffWalkVec r2)
      rw [hvec] at hsplit
      linarith
    have hgainIH : 0 ≤ wulffPolyShoelace (v + wulffWalkVec e) (wulffWalkEdges L1) -
        wulffPolyShoelace (v + wulffWalkVec e) (wulffWalkEdges L) := by linarith
    have hverts : wulffWalkVerts v (r1 :: r2 :: L1) =
        v :: (v + wulffWalkVec r1) :: wulffWalkVerts (v + wulffWalkVec e) L1 := by
      simp only [wulffWalkVerts]
      rw [add_assoc v (wulffWalkVec r1) (wulffWalkVec r2), hvec]
    refine ⟨r1 :: r2 :: L1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨ta, hta, rfl⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨tb, htb, rfl⟩
      exact hdir1 f hf
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact mul_nonneg hα he
      rcases List.mem_cons.mp hf with rfl | hf
      · exact mul_nonneg hβ he
      exact hnn1 f hf
    · simp only [wulffWalkSum, wulffWalkEdges, List.map_cons, List.sum_cons] at hsum1 ⊢
      rw [hsum1, ← add_assoc, hvec]
    · linarith
    · simp only [wulffWalkCrystEnergy, List.map_cons, List.sum_cons, r1, r2] at hen1 ⊢
      rw [hen1, hsupp, hfa, hfb, hdec, whq_cross_comb]
      ring
    · intro x hx
      rw [hverts]
      simp only [wulffWalkVerts, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hsub1 x hx))
    · intro x hx
      rw [hverts] at hx
      simp only [List.mem_cons] at hx
      have hmemv : v ∈ wulffWalkVerts v (e :: L) := by simp [wulffWalkVerts]
      have hmemve : v + wulffWalkVec e ∈ wulffWalkVerts v (e :: L) := by
        simp only [wulffWalkVerts, List.mem_cons]
        exact Or.inr (by cases L <;> simp [wulffWalkVerts])
      rcases hx with rfl | rfl | hx
      · refine ⟨x, hmemv, ?_⟩
        simp only [sub_self, norm_zero]
        have : κ * (0 : ℝ) ^ 2 = 0 := by ring
        linarith
      · -- the new vertex `v + αℓ dₐ`
        have hab : 0 ≤ (α * e.2) * (β * e.2) := mul_nonneg (mul_nonneg hα he) (mul_nonneg hβ he)
        have hκg : κ * ((α * e.2) * (β * e.2)) ≤
            wulffPolyCross (wulffWalkVec r1) (wulffWalkVec r2) := by
          rw [hgain]
          rcases eq_or_lt_of_le hab with h0 | h0
          · rw [← h0]; simp
          · rw [mul_comm κ]
            exact mul_le_mul_of_nonneg_left (hκ ta hta tb htb hcr) hab
        have n1 : ‖wulffWalkVec r1‖ ≤ α * e.2 := by
          simp only [wulffWalkVec, r1]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα he)]
          exact mul_le_of_le_one_right (mul_nonneg hα he) (whq_dir_norm _)
        have n2 : ‖wulffWalkVec r2‖ ≤ β * e.2 := by
          simp only [wulffWalkVec, r2]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ he)]
          exact mul_le_of_le_one_right (mul_nonneg hβ he) (whq_dir_norm _)
        rcases le_total (α * e.2) (β * e.2) with hle | hle
        · refine ⟨v, hmemv, ?_⟩
          rw [add_sub_cancel_left]
          have : ‖wulffWalkVec r1‖ ^ 2 ≤ (α * e.2) * (β * e.2) := by
            have h0 := norm_nonneg (wulffWalkVec r1)
            have m1 := mul_le_mul n1 n1 h0 (mul_nonneg hα he)
            have m2 := mul_le_mul_of_nonneg_left hle (mul_nonneg hα he)
            nlinarith
          have m3 := mul_le_mul_of_nonneg_left this hκ0.le
          linarith
        · refine ⟨v + wulffWalkVec e, hmemve, ?_⟩
          rw [← hvec, show v + wulffWalkVec r1 - (v + (wulffWalkVec r1 + wulffWalkVec r2)) =
            -wulffWalkVec r2 by abel, norm_neg]
          have : ‖wulffWalkVec r2‖ ^ 2 ≤ (α * e.2) * (β * e.2) := by
            have h0 := norm_nonneg (wulffWalkVec r2)
            have m1 := mul_le_mul n2 n2 h0 (mul_nonneg hβ he)
            have m2 := mul_le_mul_of_nonneg_left hle (mul_nonneg hβ he)
            nlinarith
          have m3 := mul_le_mul_of_nonneg_left this hκ0.le
          linarith
      · obtain ⟨p, hp, hpx⟩ := hnear1 x hx
        refine ⟨p, ?_, ?_⟩
        · simp only [wulffWalkVerts, List.mem_cons]; exact Or.inr hp
        · linarith


/-- Polygon vertices depend only on the angles and the `y` lengths (copy of round 22's private
`wwn_verts_congr`). -/
theorem whq_verts_congr : ∀ (U V : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ),
    U.map (fun t => (t.1, t.2.2)) = V.map (fun t => (t.1, t.2.2)) →
      wulffPolyVerts b U = wulffPolyVerts b V
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: U, t :: T, b, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [wulffPolyVerts]
    rw [h1, h2, whq_verts_congr U T _ h3]

/-- Support numbers depend only on the angles and the `y` lengths. -/
theorem whq_support_congr : ∀ (U V : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ),
    U.map (fun t => (t.1, t.2.2)) = V.map (fun t => (t.1, t.2.2)) →
      wulffPolySupport b U = wulffPolySupport b V
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: U, t :: T, b, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [wulffPolySupport]
    rw [h1, h2, whq_support_congr U T _ h3]

/-- `2|W| = Q(y)` for a closed list. -/
theorem whq_shoelace_Y (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (hY : wulffPolyYSum T = 0) :
    wulffPolyShoelace w (wulffPolyEdgesY T) = wulffPolyMixed (wulffPolyDiagY T) := by
  have hX : wulffPolyXSum (wulffPolySwap T) = 0 := by
    rw [← hY]; simp [wulffPolyXSum, wulffPolyYSum, wulffPolySwap, List.map_map, Function.comp_def]
  have h := wulffPolyShoelace_eq_mixed w (wulffPolySwap T) hX
  have e1 : wulffPolyEdgesX (wulffPolySwap T) = wulffPolyEdgesY T := by
    simp [wulffPolyEdgesX, wulffPolyEdgesY, wulffPolySwap, List.map_map, Function.comp_def]
  have e2 : wulffPolyDiagX (wulffPolySwap T) = wulffPolyDiagY T := by
    simp [wulffPolyDiagX, wulffPolyDiagY, wulffPolySwap, List.map_map, Function.comp_def]
  rw [e1, e2] at h; exact h

/-- If every point of `P` is within `r` of a point of `Q`, the same holds for their convex
hulls. -/
theorem whq_hull_thicken (P Q : List (ℝ × ℝ)) (r : ℝ)
    (h : ∀ u ∈ P, ∃ p ∈ Q, ‖u - p‖ ≤ r) :
    ∀ x ∈ convexHull ℝ {u | u ∈ P}, ∃ k ∈ convexHull ℝ {u | u ∈ Q}, ‖x - k‖ ≤ r := by
  have hconv : Convex ℝ (convexHull ℝ {u | u ∈ Q} + Metric.closedBall (0 : ℝ × ℝ) r) :=
    (convex_convexHull ℝ _).add (convex_closedBall _ _)
  have hsub : convexHull ℝ {u | u ∈ P} ⊆
      convexHull ℝ {u | u ∈ Q} + Metric.closedBall (0 : ℝ × ℝ) r := by
    refine convexHull_min (fun u hu => ?_) hconv
    obtain ⟨p, hp, hup⟩ := h u hu
    exact Set.mem_add.2 ⟨p, subset_convexHull ℝ _ hp, u - p,
      by rw [mem_closedBall_zero_iff]; exact hup, by abel⟩
  intro x hx
  obtain ⟨k, hk, b, hb, rfl⟩ := Set.mem_add.1 (hsub hx)
  refine ⟨k, hk, ?_⟩
  rw [mem_closedBall_zero_iff] at hb
  rwa [add_sub_cancel_left]

/-- Scalar part of `wulff_general_walk_hull_stable`. -/
theorem whq_b_arith (Qy κ cM K₀ E S S' Qx : ℝ) (hQy0 : 0 < Qy) (hκ0 : 0 < κ) (hcM : 0 < cM)
    (hK₀ : 0 ≤ K₀) (hS : S ≤ S') (hS'Q : S' ≤ Qx) (hMk : Qx * Qy ≤ E ^ 2) :
    0 ≤ E ^ 2 - S * Qy ∧
    K₀ * Real.sqrt (Qx - S') ≤ K₀ * Real.sqrt (1 / Qy) * Real.sqrt (E ^ 2 - S * Qy) ∧
    (∀ g : ℝ, κ * g ^ 2 ≤ S' - S → 0 ≤ g →
      g ≤ Real.sqrt (1 / (κ * Qy)) * Real.sqrt (E ^ 2 - S * Qy)) ∧
    (∀ z : ℝ, cM * (Qy * z) ^ 2 ≤ Qy * (E ^ 2 - Qx * Qy) →
      |z| ≤ Real.sqrt (1 / (cM * Qy)) * Real.sqrt (E ^ 2 - S * Qy)) := by
  have hD : 0 ≤ E ^ 2 - S * Qy := by nlinarith
  have hQS : (Qx - S) * Qy ≤ E ^ 2 - S * Qy := by nlinarith
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK₀
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hQy0]
    nlinarith
  · intro g hg hg0
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self g).trans (Real.abs_le_sqrt ?_)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have h1 : (S' - S) * Qy ≤ E ^ 2 - S * Qy := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hg hQy0.le]
  · intro z hz
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.abs_le_sqrt ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have h0 : S * Qy ≤ Qx * Qy := mul_le_mul_of_nonneg_right (hS.trans hS'Q) hQy0.le
    have h1 : Qy * (E ^ 2 - Qx * Qy) ≤ Qy * (E ^ 2 - S * Qy) :=
      mul_le_mul_of_nonneg_left (by linarith) hQy0.le
    have h2 : cM * (Qy * z) ^ 2 = (z ^ 2 * (cM * Qy)) * Qy := by ring
    rw [h2] at hz
    exact le_of_mul_le_mul_right (hz.trans h1 |>.trans_eq (mul_comm _ _)) hQy0

/-- **Wulff stability for closed walks with arbitrary edge directions (`wulff_general_walk_hull_stable`).** Let `W` be the
vertex hull of an admissible closed facet polygon `T` with positive area `|W| = Q(y)/2` and positive
support numbers at the facet normals (`0 ∈ interior W`). For every energy bound `E₀` and area floor
`σ > 0` there is `K₁ > 0` such that every closed walk `L` (any edge directions, `ℓ ≥ 0`) with
`E_W(L) ≤ E₀` and `S(L) = 2A(L) ≥ σ` has, for `λ = E_W(L)/(2|W|)` and some translation `c`, its
vertex hull `K` and `c + λW` within Hausdorff distance `K₁ √D` (sup norm), where
`D = E_W(L)² − S(L)·2|W| ≥ 0` is the Wulff deficit. -/
theorem wulff_general_walk_hull_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 → wulffWalkCrystEnergy w T L ≤ E₀ →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ c : ℝ × ℝ,
        (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₁ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₁ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) := by
  obtain ⟨κ, hκ0, hκ⟩ := whq_kappa T
  obtain ⟨γ₀, hγ₀, hγ₀le⟩ := whq_min_pos (fun t : ℝ × ℝ × ℝ => wulffSupportFn w T t.1) T hγ
  have hQyM := whq_shoelace_Y w T hY
  have hWm : 0 < wulffPolyMixed (wulffPolyDiagY T) := hQyM ▸ hW
  obtain ⟨cM, hcM, hMink⟩ := wulff_polygon_minkowski_stability T hA hY hWm
  obtain ⟨K₀, hK₀, h80⟩ := wulff_walk_hull_stable_sqrt (T.map Prod.fst) hA (E₀ / γ₀) σ hσ
  obtain ⟨Qy, hQy⟩ : ∃ x : ℝ, x = wulffPolyShoelace w (wulffPolyEdgesY T) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x : ℝ, x = (T.length : ℝ) := ⟨_, rfl⟩
  have hQy0 : 0 < Qy := hQy ▸ hW
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  obtain ⟨a1, ha1⟩ : ∃ x : ℝ, x = Real.sqrt (1 / (κ * Qy)) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x : ℝ, x = K₀ * Real.sqrt (1 / Qy) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x : ℝ, x = n * Real.sqrt (1 / (cM * Qy)) := ⟨_, rfl⟩
  have ha1' : 0 ≤ a1 := ha1 ▸ Real.sqrt_nonneg _
  have ha2' : 0 ≤ a2 := by rw [ha2]; exact mul_nonneg hK₀.le (Real.sqrt_nonneg _)
  have ha3' : 0 ≤ a3 := by rw [ha3]; exact mul_nonneg hn0 (Real.sqrt_nonneg _)
  refine ⟨a1 + a2 + a3 + 1, by linarith, ?_⟩
  intro v L hL hcl hE hσS
  rw [← hQy]
  obtain ⟨L', hdirT, hnn', hsum', hshS, henE, hsubV, hnearV⟩ :=
    whq_facet_reduce w T hA hy hY κ hκ0 hκ L v hL
  obtain ⟨T₁, hT₁⟩ : ∃ U : List (ℝ × ℝ × ℝ),
      U = T.map (fun t => (t.1, wulffWalkLength L' t.1, t.2.2)) := ⟨_, rfl⟩
  have hfst : T₁.map Prod.fst = T.map Prod.fst := by
    rw [hT₁]; simp [List.map_map, Function.comp_def]
  have hfy : T₁.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) := by
    rw [hT₁]; simp [List.map_map, Function.comp_def]
  have hA₁ : WulffPolyAngles (T₁.map Prod.fst) := hfst ▸ hA
  have hdir₁ : ∀ e ∈ L', ∃ t ∈ T₁, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨t, ht, h⟩ := hdirT e he
    exact ⟨(t.1, wulffWalkLength L' t.1, t.2.2), by rw [hT₁]; exact List.mem_map.2 ⟨t, ht, rfl⟩,
      by rw [h]⟩
  have hlen₁ : ∀ t ∈ T₁, wulffWalkLength L' t.1 = t.2.1 := by
    rw [hT₁]; intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    rfl
  have hcl' : wulffWalkSum L' = 0 := hsum'.trans hcl
  obtain ⟨hX₁, hSQ⟩ := wulff_walk_area_le v v T₁ L' hA₁ hnn' hdir₁ hlen₁ hcl'
  rw [wulffPolyShoelace_eq_mixed v T₁ hX₁] at hSQ
  have hY₁ : wulffPolyYSum T₁ = 0 := by
    rw [← hY, hT₁]; simp [wulffPolyYSum, List.map_map, Function.comp_def]
  have hdiagY : wulffPolyDiagY T₁ = wulffPolyDiagY T := by
    rw [hT₁]; simp [wulffPolyDiagY, List.map_map, Function.comp_def]
  -- the energy is the mixed form `B(x, y)`
  have hEB : wulffWalkCrystEnergy w T L = wulffPolyMixed T₁ := by
    have e1 := wulff_walk_cryst_energy_facet w T hA hy hY L' (fun e he => by
      obtain ⟨t, ht, h⟩ := hdirT e he; exact ⟨t, ht, by rw [h]⟩)
    have e2 : wulffWalkEnergy w T L' = wulffPolyEnergy w T₁ := by
      simp only [wulffWalkEnergy, wulffPolyEnergy]
      rw [whq_support_congr T₁ T w hfy]
      congr 2
      rw [hT₁]; simp [List.map_map, Function.comp_def]
    rw [← henE, e1, e2, wulffPolyEnergy_eq_mixed w T₁ hX₁ hY₁]
  have hMk := wulff_polygon_minkowski T₁ hA₁ hX₁ hY₁ (by rw [hdiagY]; exact hWm)
  rw [hdiagY, ← hQyM, ← hQy, ← hEB] at hMk
  have hSt := hMink T₁ hfy hX₁
  rw [← hQyM, ← hQy, ← hEB] at hSt
  -- the box bound `xᵢ ≤ E₀/γ₀`
  have hbox : ∀ t ∈ T₁, |t.2.1| ≤ E₀ / γ₀ := by
    intro t ht
    rw [← hlen₁ t ht]
    have hl0 : 0 ≤ wulffWalkLength L' t.1 :=
      whq_sum_nonneg _ L' fun e he => by
        split_ifs
        · exact hnn' e he
        · exact le_rfl
    rw [abs_of_nonneg hl0, le_div_iff₀ hγ₀]
    have h1 : wulffWalkLength L' t.1 ≤ (L'.map fun e => e.2).sum :=
      whq_sum_le _ _ L' fun e he => by
        split_ifs
        · exact le_rfl
        · exact hnn' e he
    have h2 : γ₀ * (L'.map fun e => e.2).sum ≤ wulffWalkCrystEnergy w T L' := by
      rw [← List.sum_map_mul_left]
      refine whq_sum_le _ _ L' fun e he => ?_
      obtain ⟨s, hs, hes⟩ := hdirT e he
      have := hγ₀le s hs
      rw [hes, mul_comm]
      exact mul_le_mul_of_nonneg_left this (hnn' e he)
    rw [henE] at h2
    nlinarith
  have hfloor : σ ≤ wulffPolyMixed (wulffPolyDiagX T₁) := by linarith
  obtain ⟨c₁, hA1, hA2⟩ := h80 T₁ hfst hbox hfloor v
    ((wulffWalkCrystEnergy w T L / Qy) • w) L' hnn' hdir₁ hlen₁ hcl'
  -- scalar estimates
  obtain ⟨hD0, hδ', hrad, hzb⟩ := whq_b_arith Qy κ cM K₀ (wulffWalkCrystEnergy w T L)
    (wulffPolyShoelace v (wulffWalkEdges L)) (wulffPolyShoelace v (wulffWalkEdges L'))
    (wulffPolyMixed (wulffPolyDiagX T₁)) hQy0 hκ0 hcM hK₀.le hshS hSQ hMk
  rw [← ha2] at hδ'
  rw [← ha1] at hrad
  -- vertices of the reduced walk are near those of the walk
  have hnear : ∀ u ∈ wulffWalkVerts v L', ∃ p ∈ wulffWalkVerts v L,
      ‖u - p‖ ≤ a1 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
        wulffPolyShoelace v (wulffWalkEdges L) * Qy) := by
    intro u hu
    obtain ⟨p, hp, hup⟩ := hnearV u hu
    exact ⟨p, hp, hrad _ hup (norm_nonneg _)⟩
  -- `η ≤ a3 √D`
  set lam := wulffWalkCrystEnergy w T L / Qy with hlam
  have hη : (T₁.map fun t => |t.2.1 - lam * t.2.2|).sum ≤
      a3 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
        wulffPolyShoelace v (wulffWalkEdges L) * Qy) := by
    have hterm : ∀ t ∈ T₁, |t.2.1 - lam * t.2.2| ≤ Real.sqrt (1 / (cM * Qy)) *
        Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 - wulffPolyShoelace v (wulffWalkEdges L) * Qy) := by
      intro t ht
      apply hzb
      have hsq : (Qy * t.2.1 - wulffWalkCrystEnergy w T L * t.2.2) ^ 2 ≤
          (T₁.map fun t => (Qy * t.2.1 - wulffWalkCrystEnergy w T L * t.2.2) ^ 2).sum :=
        List.single_le_sum (fun x hx => by
          obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; exact sq_nonneg _) _
          (List.mem_map.2 ⟨t, ht, rfl⟩)
      have e : Qy * (t.2.1 - lam * t.2.2) = Qy * t.2.1 - wulffWalkCrystEnergy w T L * t.2.2 := by
        rw [hlam, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hQy0.ne']
      rw [e]
      have := mul_le_mul_of_nonneg_left hsq hcM.le
      linarith
    have := whq_sum_le_card (fun t : ℝ × ℝ × ℝ => |t.2.1 - lam * t.2.2|) _ T₁ hterm
    have hlen : (T₁.length : ℝ) = n := by rw [hn, hT₁, List.length_map]
    rw [hlen, ← mul_assoc, ← ha3] at this
    exact this
  have hverts₁ : wulffPolyVerts w T₁ = wulffPolyVerts w T := whq_verts_congr T₁ T w hfy
  have h47 := wulff_poly_hull_lipschitz lam T₁ (lam • w) w
  rw [hverts₁, sub_self, norm_zero, zero_add] at h47
  have hsD := Real.sqrt_nonneg (wulffWalkCrystEnergy w T L ^ 2 -
    wulffPolyShoelace v (wulffWalkEdges L) * Qy)
  refine ⟨c₁, fun k hk => ?_, fun q hq => ?_⟩
  · have hk' : k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L'} :=
      convexHull_mono (fun u hu => hsubV u hu) hk
    obtain ⟨q₁, hq₁, hkq⟩ := hA1 k hk'
    obtain ⟨q, hq, hqq⟩ := h47.1 q₁ hq₁
    refine ⟨q, hq, ?_⟩
    calc ‖k - (c₁ + lam • q)‖ = ‖(k - (c₁ + q₁)) + (q₁ - lam • q)‖ := by congr 1; abel
      _ ≤ ‖k - (c₁ + q₁)‖ + ‖q₁ - lam • q‖ := norm_add_le _ _
      _ ≤ a2 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * Qy) +
          a3 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * Qy) :=
          add_le_add (hkq.trans hδ') (hqq.trans hη)
      _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only [ha1']) hsD
  · obtain ⟨q₁, hq₁, hqq⟩ := h47.2 q hq
    obtain ⟨k', hk', hkq⟩ := hA2 q₁ hq₁
    obtain ⟨k, hk, hkk⟩ := whq_hull_thicken _ _ _ hnear k' hk'
    refine ⟨k, hk, ?_⟩
    calc ‖k - (c₁ + lam • q)‖ = ‖(k - k') + (k' - (c₁ + q₁)) + (q₁ - lam • q)‖ := by
          congr 1; abel
      _ ≤ ‖k - k'‖ + ‖k' - (c₁ + q₁)‖ + ‖q₁ - lam • q‖ := norm_add₃_le
      _ ≤ a1 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * Qy) +
          a2 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * Qy) +
          a3 * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * Qy) := by
          rw [norm_sub_rev k k']
          exact add_le_add (add_le_add hkk (hkq.trans hδ')) (hqq.trans hη)
      _ ≤ _ := by
          rw [← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only) hsD


/-! ### Part C: closed absolutely continuous curves -/

/-- Vertices of the inscribed walk with mesh points `f m, f (m+1), …, f (m+n)`. -/
theorem whq_mesh_verts (f : ℕ → ℝ × ℝ) : ∀ (m n : ℕ),
    wulffWalkVerts (f m) ((List.range' m n).map fun k => wcvEntry (f (k + 1) - f k)) =
      (List.range' m (n + 1)).map f
  | m, 0 => by simp [wulffWalkVerts]
  | m, n + 1 => by
    have ih := whq_mesh_verts f (m + 1) n
    have e1 : List.range' m (n + 1) = m :: List.range' (m + 1) n := by rw [List.range'_succ]
    have e2 : List.range' m (n + 1 + 1) = m :: List.range' (m + 1) (n + 1) := by
      rw [List.range'_succ]
    rw [e1, e2, List.map_cons, List.map_cons, wulffWalkVerts, wcv_entry_vec,
      show f m + (f (m + 1) - f m) = f (m + 1) by abel, ih]

/-- `√(D + τ) ≤ √D + √τ` for `τ ≥ 0` (any sign of `D`). -/
theorem whq_sqrt_add (D τ : ℝ) (hτ : 0 ≤ τ) :
    Real.sqrt (D + τ) ≤ Real.sqrt D + Real.sqrt τ := by
  rcases le_total 0 D with hD | hD
  · have h1 : D + τ ≤ (Real.sqrt D + Real.sqrt τ) ^ 2 := by
      have a1 := Real.sq_sqrt hD
      have a2 := Real.sq_sqrt hτ
      have a3 := mul_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg τ)
      nlinarith
    calc Real.sqrt (D + τ) ≤ Real.sqrt ((Real.sqrt D + Real.sqrt τ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt D + Real.sqrt τ :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · calc Real.sqrt (D + τ) ≤ Real.sqrt τ := Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt D + Real.sqrt τ := le_add_of_nonneg_left (Real.sqrt_nonneg _)

/-- **Wulff stability for closed curves against a polygonal Wulff shape (`wulff_curve_hull_stable`).** Let `W` be the
vertex hull of an admissible closed facet polygon `T` with positive area and positive support
numbers at the facet normals (`0 ∈ interior W`). For every energy bound `E₀` and area floor `σ > 0`
there is `K₁ > 0` such that every closed curve `γ` with absolutely continuous coordinates on
`[0,1]` (in particular every Lipschitz or piecewise C¹ closed curve), `E_W(γ) ≤ E₀` and
`2A(γ) > σ`, and every `ε > 0`, have a translation `c` and a factor `λ` with: every point of
`γ([0,1])` within `K₁ √D + ε` of `c + λW`, and every point of `c + λW` within `K₁ √D + ε` of the
convex hull of `γ([0,1])` (sup norm), where `D = E_W(γ)² − 2A(γ)·2|W|` is the Wulff deficit. So the
Hausdorff distance from the convex hull of the curve to the family of translates and dilates of `W`
is at most `K₁ √D`. -/
theorem wulff_curve_hull_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∀ ε > 0, ∃ (c : ℝ × ℝ) (lam : ℝ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + lam • q)‖ ≤
            K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + lam • q)‖ ≤
              K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
                wulffCurveArea2 γ *
                  (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) := by
  obtain ⟨K₁, hK₁, hB⟩ := wulff_general_walk_hull_stable w T hA hy hY hW hγ E₀ σ hσ
  refine ⟨K₁, hK₁, ?_⟩
  intro γ h1 h2 hcl hE hA2 ε hε
  obtain ⟨W, hWdef⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  rw [← hWdef] at hE ⊢
  obtain ⟨Qy, hQydef⟩ : ∃ x : ℝ, x = wulffPolyShoelace w (wulffPolyEdgesY T) := ⟨_, rfl⟩
  have hQy0 : 0 < Qy := hQydef ▸ hW
  have hvolW : 2 * (volume W).toReal = Qy := by
    rw [hWdef, wulff_polygon_volume_eq w T hA hy hY hW, ENNReal.toReal_ofReal (by linarith),
      hQydef]
    ring
  rw [hvolW]
  have hhalf : wulffPolyHalfPlanes w T = W := by rw [hWdef]; exact wulff_halfplanes_eq_convexHull w T hA hy hY
  have hsupp : ∀ ψ, wulffSupportFn w T ψ = wulffSetSupport W ψ := by
    intro ψ; rw [wulff_support_fn_eq_sSup w T hA hy hY ψ, hhalf]
  have h0W : (0 : ℝ × ℝ) ∈ W := by
    rw [← hhalf]
    simp only [wulffPolyHalfPlanes, Set.mem_ofPred_eq]
    intro P Q t hT
    have ht : t ∈ T := by rw [hT]; simp
    rw [← wulff_support_fn_facet w T hA hy hY P Q t hT]
    have := hγ t ht
    simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero]
    exact this.le
  have hWb : Bornology.IsBounded W := by
    rw [hWdef]; exact ((List.finite_toSet (wulffPolyVerts w T)).isCompact_convexHull ℝ).isBounded
  have h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2 := by
    intro v L hL hc
    rw [hvolW, ← hhalf, wulff_walk_set_energy_eq w T hA hy hY L, hQydef]
    exact wulff_general_walk_energy_sq v w w T L hA hy hY hW hL hc
  have mesh := wca_mesh W hWb h0W h23 γ (deriv γ) (wca_continuousOn h1 h2) (wca_ftc h1 h2) hcl
  rw [hvolW] at mesh
  -- choice of the mesh
  set E := wulffCurveEnergy W γ with hEdef
  set A2 := wulffCurveArea2 γ with hA2def
  set G := ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ with hGdef
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  obtain ⟨τ, hτdef⟩ : ∃ x : ℝ, x = (ε / (2 * K₁)) ^ 2 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hsτ : K₁ * Real.sqrt τ = ε / 2 := by
    rw [hτdef, Real.sqrt_sq (by positivity)]
    calc K₁ * (ε / (2 * K₁)) = ε / 2 * (K₁ / K₁) := by ring
      _ = ε / 2 := by rw [div_self hK₁.ne', mul_one]
  obtain ⟨τ₀, hτ₀def⟩ : ∃ x : ℝ, x = min (A2 - σ) (τ / (Qy + 1)) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀def]; exact lt_min (by linarith) (by positivity)
  have hτ₀1 : τ₀ ≤ A2 - σ := hτ₀def ▸ min_le_left _ _
  have hτ₀2 : τ₀ ≤ τ / (Qy + 1) := hτ₀def ▸ min_le_right _ _
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = τ₀ / (4 * (G + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηG : 2 * η * G ≤ τ₀ / 2 := by
    have e : η * (4 * (G + 1)) = τ₀ := by rw [hηdef]; exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨N, hN⟩ := mesh η hη
  have hunif := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (wca_continuousOn h1 h2))
  obtain ⟨δu, hδu, hδuγ⟩ := hunif (ε / 2) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_gt (1 / δu)
  set n : ℕ := max N (N' + 1) with hndef
  have hnN : N ≤ n := le_max_left _ _
  have hnN' : N' + 1 ≤ n := le_max_right _ _
  have hnpos : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left 1 N') hnN'
    linarith
  have hinv : 1 / (n : ℝ) < δu := by
    have h1' : (N' : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self N') hnN'
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδu] at hN'
    nlinarith
  obtain ⟨e0, e1, -, e3⟩ := hN n hnN
  -- the inscribed walk
  set f : ℕ → ℝ × ℝ := fun k => γ ((k : ℝ) / n) with hfdef
  have hf0 : f 0 = γ 0 := by simp [f]
  have hfn : f n = γ 1 := by simp only [f]; rw [div_self hnpos.ne']
  set L : List (ℝ × ℝ) := (List.range' 0 n).map fun k => wcvEntry (f (k + 1) - f k) with hLdef
  have hedges : wulffWalkEdges L = (List.range' 0 n).map fun k => f (k + 1) - f k := by
    simp only [wulffWalkEdges, L, List.map_map]
    congr 1
    funext k
    exact wcv_entry_vec _
  have hLnn : ∀ e ∈ L, 0 ≤ e.2 := by
    intro e he
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
    exact norm_nonneg _
  have hLclosed : wulffWalkSum L = 0 := by
    rw [wulffWalkSum, hedges, wcv_list_sum]
    simp only [zero_add]
    rw [Finset.sum_range_sub f n, hfn, hf0, hcl, sub_self]
  have hS : wulffPolyShoelace (f 0) (wulffWalkEdges L) = wulffCurveMeshArea2 γ n := by
    rw [hedges, wcv_shoelace]; simp only [zero_add]; rfl
  have hen : wulffWalkCrystEnergy w T L = wulffCurveMeshEnergy W γ n := by
    rw [wulffWalkCrystEnergy, List.map_map]
    rw [show ((fun e : ℝ × ℝ => e.2 * wulffSupportFn w T e.1) ∘
        fun k => wcvEntry (f (k + 1) - f k)) = fun k => wulffSetSupportVec W (f (k + 1) - f k)
        from funext fun k => by
          simp only [Function.comp_apply]; rw [hsupp]; exact wcv_entry_energy W _]
    rw [wcv_list_sum]; simp only [zero_add]; rfl
  have hEn : wulffCurveMeshEnergy W γ n ≤ E := e1
  have hSn : |wulffCurveMeshArea2 γ n - A2| ≤ 2 * η * G := e3
  have hSlo := (abs_le.1 hSn).1
  have hσS : σ ≤ wulffPolyShoelace (f 0) (wulffWalkEdges L) := by rw [hS]; linarith
  obtain ⟨c, hc1, hc2⟩ := hB (f 0) L hLnn hLclosed (by rw [hen]; linarith) hσS
  rw [← hWdef, ← hQydef, hen, hS] at hc1 hc2
  -- the deficit of the inscribed polygon
  have hDn : wulffCurveMeshEnergy W γ n ^ 2 - wulffCurveMeshArea2 γ n * Qy ≤
      (E ^ 2 - A2 * Qy) + τ := by
    have k1 : wulffCurveMeshEnergy W γ n ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ e0 hEn 2
    have k2 : (A2 - 2 * η * G) * Qy ≤ wulffCurveMeshArea2 γ n * Qy :=
      mul_le_mul_of_nonneg_right (by linarith) hQy0.le
    have k3 : 2 * η * G * Qy ≤ τ := by
      have : 2 * η * G ≤ τ / (Qy + 1) := by linarith
      calc 2 * η * G * Qy ≤ τ / (Qy + 1) * Qy := mul_le_mul_of_nonneg_right this hQy0.le
        _ ≤ τ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
    nlinarith
  have hroot : K₁ * Real.sqrt (wulffCurveMeshEnergy W γ n ^ 2 - wulffCurveMeshArea2 γ n * Qy) ≤
      K₁ * Real.sqrt (E ^ 2 - A2 * Qy) + ε / 2 := by
    rw [← hsτ, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hDn).trans (whq_sqrt_add _ _ hτ.le)) hK₁.le
  have hvmem : ∀ j : ℕ, j ≤ n → f j ∈ wulffWalkVerts (f 0) L := by
    intro j hj
    rw [hLdef, whq_mesh_verts f 0 n]
    exact List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩, rfl⟩
  refine ⟨c, wulffCurveMeshEnergy W γ n / Qy, fun s hs => ?_, fun q hq => ?_⟩
  · -- a mesh point next to `γ s`
    set j : ℕ := ⌊s * n⌋₊ with hjdef
    have hsn0 : 0 ≤ s * n := mul_nonneg hs.1 hnpos.le
    have hj1 : (j : ℝ) ≤ s * n := Nat.floor_le hsn0
    have hj2 : s * n < j + 1 := Nat.lt_floor_add_one _
    have hjn : j ≤ n := by
      have : (j : ℝ) ≤ n := hj1.trans (by nlinarith [hs.2])
      exact_mod_cast this
    have hjI : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hnpos]; exact_mod_cast hjn⟩
    have hdist : dist s ((j : ℝ) / n) < δu := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : (j : ℝ) / n ≤ s := by rw [div_le_iff₀ hnpos]; linarith
        linarith [hδu]
      · have : s - (j : ℝ) / n < 1 / n := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hnpos]; linarith
        linarith
    have hγj : ‖γ s - f j‖ < ε / 2 := by
      have := hδuγ s hs _ hjI hdist
      rwa [dist_eq_norm] at this
    obtain ⟨q, hq, hfq⟩ := hc1 (f j) (subset_convexHull ℝ _ (hvmem j hjn))
    refine ⟨q, hq, ?_⟩
    calc ‖γ s - (c + (wulffCurveMeshEnergy W γ n / Qy) • q)‖ =
          ‖(γ s - f j) + (f j - (c + (wulffCurveMeshEnergy W γ n / Qy) • q))‖ := by
          congr 1; abel
      _ ≤ ‖γ s - f j‖ + ‖f j - (c + (wulffCurveMeshEnergy W γ n / Qy) • q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · obtain ⟨k, hk, hkq⟩ := hc2 q hq
    refine ⟨k, convexHull_mono (fun u hu => ?_) hk, by linarith⟩
    have hu' : u ∈ wulffWalkVerts (f 0) L := hu
    rw [hLdef, whq_mesh_verts f 0 n] at hu'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu'
    have hj' := List.mem_range'_1.1 hj
    refine ⟨(j : ℝ) / n, ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one hnpos]; exact_mod_cast (by omega : j ≤ n)


/-- **Wulff stability for closed Lipschitz curves (`wulff_curve_hull_stable_lipschitz`).** `wulff_curve_hull_stable` for closed curves that are
Lipschitz on `[0,1]` (via `wca_absCont_of_lipschitz`). -/
theorem wulff_curve_hull_stable_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (γ : ℝ → ℝ × ℝ) (K : NNReal), LipschitzOnWith K γ (Icc 0 1) →
      γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∀ ε > 0, ∃ (c : ℝ × ℝ) (lam : ℝ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + lam • q)‖ ≤
            K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + lam • q)‖ ≤
              K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
                wulffCurveArea2 γ *
                  (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) := by
  obtain ⟨K₁, hK₁, h⟩ := wulff_curve_hull_stable w T hA hy hY hW hγ E₀ σ hσ
  refine ⟨K₁, hK₁, fun γ K hlip hcl hE hA2 => ?_⟩
  obtain ⟨h1, h2⟩ := wca_absCont_of_lipschitz hlip
  exact h γ h1 h2 hcl hE hA2

end Coelestis.Surface
