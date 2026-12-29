import Coelestis.Surface.WulffCurveAbsCont

/-!
# SF-09 · Quantitative stability of the polygonal Wulff inequality

**Theory.** Stability of the planar crystalline Wulff inequality for an admissible convex Wulff
polygon `W` (edge lengths `yᵢ` on admissible facet directions `dᵢ`, rounds 1–12). On closed
edge-length vectors the area is the quadratic form `Q` and the energy the mixed form `B(·, y)`;
Minkowski's inequality `Q(x) Q(y) ≤ B(x,y)²` (SF-09.1) has equality only for `x = λy` (SF-09.6).

**Results.**
* `wulff_polygon_minkowski_stability`: there is `c > 0`, depending only on the facet directions and
  on `y`, such that every closed length vector `x` (signed lengths allowed) on the same directions
  satisfies `c ∑ᵢ (Q(y) xᵢ − B(x,y) yᵢ)² ≤ Q(y) (B(x,y)² − Q(x) Q(y))`; with `λ = B/Q(y)`:
  `∑ (xᵢ − λyᵢ)² ≤ (B² − Q(x)Q(y)) / (c Q(y))`.
* `wulff_walk_deficit_stability`: for `W` the convex hull of the vertices of the Wulff polygon and
  every closed walk `L` (non-negative lengths, arbitrary directions) there are facet lengths `x`
  (closed, `xᵢ ≥ 0`, the facet reduction of `L` followed by its convex rearrangement) with
  `E_W(L) = B(x,y)`, `2A(L) ≤ Q(x)`, and the Wulff deficit `D = E_W(L)² − 2A(L)·2|W|` controls both
  the distance of `x` from the ray of `y`, `c ∑ (2|W| xᵢ − E yᵢ)² ≤ 2|W| D`, and the area gap,
  `2|W| (Q(x) − 2A(L)) ≤ D`. `|W|` is the Lebesgue measure.

**Assumptions.** Facet angles admissible (`WulffPolyAngles`), `W` closed with `Q(y) > 0` (and
`yᵢ ≥ 0`, `W` the vertex hull, for the walk form); competitors closed; walk lengths `≥ 0`.

**Not covered.** Hausdorff closeness of the competitor (or its vertex hull) to `c + kW`: the deficit
controls the reduced length vector and the area gap to the convex rearrangement, but turning a small
rearrangement gap into Hausdorff closeness of a non-convex walk is not proved; non-polygonal `W`;
curves (the equality characterisation of SF-09.17 remains open); dimension three.

**Proof sketch.** Write `z = Q(y)x − B y`; then `B(z,y) = 0` and `Q(z) = −Q(y)(B² − Q(x)Q(y))`.
By SF-09.1 and SF-09.6, `Q < 0` on the nonzero closed vectors with `B(·,y) = 0`, so `Q` attains a
negative maximum `−c` on the compact set of such vectors with `∑ zᵢ² = 1`; homogeneity gives
`−Q(z) ≥ c ∑ zᵢ²`. Length vectors are coordinates `ℕ → ℝ` read off the facet list (`wmsL`).
For walks: facet reduction (`wulff_walk_facet_reduction`), rearrangement (`wulff_walk_area_le`), the set form of the energy
(`wulff_halfplanes_eq_convexHull`, round 6) and `|W| = Q(y)/2` (`wulff_polygon_volume_eq`).

Catalogue: SF-09 (unnumbered `wulff_polygon_minkowski_stability`, `wulff_walk_deficit_stability`; helpers `wms*` unnumbered).

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory

/-! ### Length vectors as coordinates -/

/-- The facet list with angles `φs` and lengths `x i`, `y i` read from index `0`. -/
def wmsL : List ℝ → (ℕ → ℝ) → (ℕ → ℝ) → List (ℝ × ℝ × ℝ)
  | [], _, _ => []
  | a :: l, x, y => (a, x 0, y 0) :: wmsL l (fun i => x (i + 1)) (fun i => y (i + 1))

/-- Edge sum `∑ xᵢ dᵢ`. -/
noncomputable def wmsS : List ℝ → (ℕ → ℝ) → ℝ × ℝ
  | [], _ => 0
  | a :: l, x => x 0 • wulffPolyDir a + wmsS l (fun i => x (i + 1))

/-- `∑ xᵢ²` over the indices of `φs`. -/
def wmsN : List ℝ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | _ :: l, x => x 0 ^ 2 + wmsN l (fun i => x (i + 1))

/-- The mixed form `B(x, y)` on the facet list. -/
noncomputable def wmsM (φs : List ℝ) (x y : ℕ → ℝ) : ℝ := wulffPolyMixed (wmsL φs x y)

theorem wms_fst : ∀ (φs : List ℝ) (x y : ℕ → ℝ), (wmsL φs x y).map Prod.fst = φs
  | [], _, _ => rfl
  | a :: l, x, y => by simp [wmsL, wms_fst l]

theorem wms_xsum : ∀ (φs : List ℝ) (x y : ℕ → ℝ), wulffPolyXSum (wmsL φs x y) = wmsS φs x
  | [], _, _ => xsum_nil
  | a :: l, x, y => by simp [wmsL, xsum_cons, wms_xsum l, wmsS]

theorem wms_ysum : ∀ (φs : List ℝ) (x y : ℕ → ℝ), wulffPolyYSum (wmsL φs x y) = wmsS φs y
  | [], _, _ => ysum_nil
  | a :: l, x, y => by simp [wmsL, ysum_cons, wms_ysum l, wmsS]

theorem wms_diagX : ∀ (φs : List ℝ) (x y : ℕ → ℝ), wulffPolyDiagX (wmsL φs x y) = wmsL φs x x
  | [], _, _ => rfl
  | a :: l, x, y => by simp [wmsL, diagX_cons, wms_diagX l]

theorem wms_diagY : ∀ (φs : List ℝ) (x y : ℕ → ℝ), wulffPolyDiagY (wmsL φs x y) = wmsL φs y y
  | [], _, _ => rfl
  | a :: l, x, y => by simp [wmsL, diagY_cons, wms_diagY l]

theorem wms_M_cons (a : ℝ) (l : List ℝ) (x y : ℕ → ℝ) :
    wmsM (a :: l) x y = x 0 * wulffPolyCross (wulffPolyDir a) (wmsS l (fun i => y (i + 1))) +
      wmsM l (fun i => x (i + 1)) (fun i => y (i + 1)) := by
  simp only [wmsM, wmsL, mixed_cons, wms_ysum]

theorem wms_S_lin (a b : ℝ) : ∀ (φs : List ℝ) (x y : ℕ → ℝ),
    wmsS φs (fun i => a * x i + b * y i) = a • wmsS φs x + b • wmsS φs y
  | [], _, _ => by simp [wmsS]
  | c :: l, x, y => by
    simp only [wmsS, wms_S_lin a b l]
    simp only [add_smul, smul_add, mul_smul]
    abel

theorem wms_M_lin_left (a b : ℝ) : ∀ (φs : List ℝ) (x x' y : ℕ → ℝ),
    wmsM φs (fun i => a * x i + b * x' i) y = a * wmsM φs x y + b * wmsM φs x' y
  | [], _, _, _ => by simp [wmsM, wmsL, mixed_nil]
  | c :: l, x, x', y => by
    simp only [wms_M_cons, wms_M_lin_left a b l]
    ring

theorem wms_M_lin_right (a b : ℝ) : ∀ (φs : List ℝ) (x y y' : ℕ → ℝ),
    wmsM φs x (fun i => a * y i + b * y' i) = a * wmsM φs x y + b * wmsM φs x y'
  | [], _, _, _ => by simp [wmsM, wmsL, mixed_nil]
  | c :: l, x, y, y' => by
    simp only [wms_M_cons, wms_M_lin_right a b l, wms_S_lin]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

theorem wms_M_sym : ∀ (φs : List ℝ) (x y : ℕ → ℝ),
    wmsM φs x y - wmsM φs y x = wulffPolyCross (wmsS φs x) (wmsS φs y)
  | [], _, _ => by simp [wmsM, wmsL, mixed_nil, wmsS, wulffPolyCross]
  | c :: l, x, y => by
    have ih := wms_M_sym l (fun i => x (i + 1)) (fun i => y (i + 1))
    simp only [wms_M_cons, wmsS]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at ih ⊢
    linear_combination ih

theorem wms_N_smul (a : ℝ) : ∀ (φs : List ℝ) (x : ℕ → ℝ),
    wmsN φs (fun i => a * x i) = a ^ 2 * wmsN φs x
  | [], _ => by simp [wmsN]
  | c :: l, x => by
    simp only [wmsN, wms_N_smul a l]
    ring

theorem wms_N_nonneg : ∀ (φs : List ℝ) (x : ℕ → ℝ), 0 ≤ wmsN φs x
  | [], _ => le_rfl
  | c :: l, x => by simp only [wmsN]; exact add_nonneg (sq_nonneg _) (wms_N_nonneg l _)

theorem wms_N_ge : ∀ (φs : List ℝ) (x : ℕ → ℝ) (i : ℕ), i < φs.length → x i ^ 2 ≤ wmsN φs x
  | [], _, _, h => by simp at h
  | c :: l, x, 0, _ => by simp only [wmsN]; exact le_add_of_nonneg_right (wms_N_nonneg l _)
  | c :: l, x, i + 1, h => by
    simp only [wmsN]
    exact le_add_of_nonneg_of_le (sq_nonneg _)
      (wms_N_ge l (fun i => x (i + 1)) i (by simpa using h))

theorem wms_N_list (q b : ℝ) : ∀ (φs : List ℝ) (x y : ℕ → ℝ),
    ((wmsL φs x y).map fun t => (q * t.2.1 + b * t.2.2) ^ 2).sum =
      wmsN φs (fun i => q * x i + b * y i)
  | [], _, _ => rfl
  | c :: l, x, y => by simp [wmsL, wmsN, wms_N_list q b l]

theorem wms_N_zero : ∀ (φs : List ℝ), wmsN φs (fun _ => 0) = 0
  | [] => rfl
  | c :: l => by simp [wmsN, wms_N_zero l]

/-- If `xᵢ = λ yᵢ` on the list, the list is that of `λ y`. -/
theorem wms_prop (lam : ℝ) : ∀ (φs : List ℝ) (x y : ℕ → ℝ),
    (∀ t ∈ wmsL φs x y, t.2.1 = lam * t.2.2) → wmsL φs x y = wmsL φs (fun i => lam * y i) y
  | [], _, _, _ => rfl
  | c :: l, x, y, h => by
    simp only [wmsL, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [h.1, wms_prop lam l _ _ h.2]

/-- Every facet list with the angles and `y` lengths of `T` is `wmsL` of its coordinates. -/
theorem wms_rep : ∀ (T T' : List (ℝ × ℝ × ℝ)),
    T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      T' = wmsL (T.map Prod.fst) (fun i => (T'.getD i 0).2.1) (fun i => (T.getD i 0).2.2)
  | [], T', h => by simpa [wmsL] using h
  | _ :: _, [], h => by simp at h
  | ⟨a, b, c⟩ :: T, ⟨a', b', c'⟩ :: T', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
    simp only [List.map_cons, wmsL, List.getD_cons_zero, List.getD_cons_succ]
    rw [← wms_rep T T' h3]

theorem wms_S_cont : ∀ (φs : List ℝ), Continuous (wmsS φs)
  | [] => continuous_const
  | c :: l => by
    have hsh : Continuous fun (x : ℕ → ℝ) (i : ℕ) => x (i + 1) :=
      continuous_pi fun i => continuous_apply (i + 1)
    have he : wmsS (c :: l) = fun x => x 0 • wulffPolyDir c + wmsS l (fun i => x (i + 1)) :=
      funext fun x => by simp only [wmsS]
    rw [he]
    exact ((continuous_apply 0).smul continuous_const).add ((wms_S_cont l).comp hsh)

theorem wms_N_cont : ∀ (φs : List ℝ), Continuous (wmsN φs)
  | [] => continuous_const
  | c :: l => by
    have hsh : Continuous fun (x : ℕ → ℝ) (i : ℕ) => x (i + 1) :=
      continuous_pi fun i => continuous_apply (i + 1)
    have he : wmsN (c :: l) = fun x => x 0 ^ 2 + wmsN l (fun i => x (i + 1)) :=
      funext fun x => by simp only [wmsN]
    rw [he]
    exact ((continuous_apply 0).pow 2).add ((wms_N_cont l).comp hsh)

theorem wms_M_cont_left : ∀ (φs : List ℝ) (y : ℕ → ℝ), Continuous fun x => wmsM φs x y
  | [], _ => continuous_const
  | c :: l, y => by
    have hsh : Continuous fun (x : ℕ → ℝ) (i : ℕ) => x (i + 1) :=
      continuous_pi fun i => continuous_apply (i + 1)
    simp only [wms_M_cons]
    exact ((continuous_apply 0).mul continuous_const).add
      ((wms_M_cont_left l (fun i => y (i + 1))).comp hsh)

theorem wms_Q_cont : ∀ (φs : List ℝ), Continuous fun x => wmsM φs x x
  | [] => continuous_const
  | c :: l => by
    have hsh : Continuous fun (x : ℕ → ℝ) (i : ℕ) => x (i + 1) :=
      continuous_pi fun i => continuous_apply (i + 1)
    have hS := (wms_S_cont l).comp hsh
    simp only [wms_M_cons, wulffPolyCross]
    exact ((continuous_apply 0).mul ((continuous_const.mul (continuous_snd.comp hS)).sub
      (continuous_const.mul (continuous_fst.comp hS)))).add ((wms_Q_cont l).comp hsh)

/-! ### The coercivity constant -/

/-- `Q` is negative definite on the closed vectors `B`-orthogonal to `y`, with a uniform constant. -/
theorem wms_core (φs : List ℝ) (y : ℕ → ℝ) (hA : WulffPolyAngles φs) (hY : wmsS φs y = 0)
    (hW : 0 < wmsM φs y y) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ → ℝ, (∀ i, φs.length ≤ i → z i = 0) → wmsS φs z = 0 →
      wmsM φs z y = 0 → c * wmsN φs z ≤ -wmsM φs z z := by
  have hmink : ∀ z, wmsS φs z = 0 → wmsM φs z z * wmsM φs y y ≤ wmsM φs z y ^ 2 := by
    intro z hz
    have := wulff_polygon_minkowski (wmsL φs z y) (by rw [wms_fst]; exact hA)
      (by rw [wms_xsum]; exact hz) (by rw [wms_ysum]; exact hY) (by rw [wms_diagY]; exact hW)
    rwa [wms_diagX, wms_diagY] at this
  have hneg : ∀ z, wmsS φs z = 0 → wmsM φs z y = 0 → wmsM φs z z ≤ 0 := by
    intro z hz hzy
    have := hmink z hz
    rw [hzy] at this
    nlinarith
  have hstrict : ∀ z, wmsS φs z = 0 → wmsM φs z y = 0 → wmsM φs z z = 0 → wmsN φs z = 0 := by
    intro z hz hzy hzz
    obtain ⟨lam, hlam⟩ := wulff_polygon_minkowski_eq (wmsL φs z y) (by rw [wms_fst]; exact hA)
      (by rw [wms_xsum]; exact hz) (by rw [wms_ysum]; exact hY) (by rw [wms_diagY]; exact hW)
      (by
        rw [wms_diagX, wms_diagY]
        change wmsM φs z z * wmsM φs y y = wmsM φs z y ^ 2
        rw [hzz, hzy]; ring)
    have hL := wms_prop lam φs z y hlam
    have hB : wmsM φs z y = lam * wmsM φs y y := by
      have := wms_M_lin_left lam 0 φs y y y
      simp only [zero_mul, add_zero] at this
      rw [← this]
      show wulffPolyMixed (wmsL φs z y) = wulffPolyMixed (wmsL φs (fun i => lam * y i) y)
      rw [hL]
    have hlam0 : lam = 0 := by
      rw [hzy] at hB
      rcases mul_eq_zero.1 hB.symm with h | h
      · exact h
      · exact absurd h hW.ne'
    have hN := wms_N_list 1 0 φs z y
    rw [hL] at hN
    simp only [one_mul, zero_mul, add_zero, hlam0] at hN
    rw [← hN]
    have := wms_N_list 1 0 φs (fun _ => 0) y
    simp only [one_mul, zero_mul, add_zero] at this
    rw [this, wms_N_zero]
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℕ → ℝ), K = (Set.pi univ fun _ => Icc (-1 : ℝ) 1) ∩
      {z | wmsS φs z = 0} ∩ {z | wmsM φs z y = 0} ∩ {z | wmsN φs z = 1} := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸
    (((isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (wms_S_cont φs) continuous_const)).inter_right
      (isClosed_eq (wms_M_cont_left φs y) continuous_const)).inter_right
      (isClosed_eq (wms_N_cont φs) continuous_const)
  -- normalization of a nonzero admissible `z` into `K`
  have hnorm : ∀ z : ℕ → ℝ, (∀ i, φs.length ≤ i → z i = 0) → wmsS φs z = 0 →
      wmsM φs z y = 0 → 0 < wmsN φs z →
      (fun i => (Real.sqrt (wmsN φs z))⁻¹ * z i) ∈ K ∧
        wmsM φs (fun i => (Real.sqrt (wmsN φs z))⁻¹ * z i)
          (fun i => (Real.sqrt (wmsN φs z))⁻¹ * z i) = (wmsN φs z)⁻¹ * wmsM φs z z := by
    intro z hzero hz hzy hpos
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
      refine Set.mem_inter (Set.mem_inter (Set.mem_inter (Set.mem_univ_pi.2 fun i => ?_) ?_) ?_) ?_
      · by_cases hi : i < φs.length
        · have h1 : |z i| ≤ r := Real.abs_le_sqrt (wms_N_ge φs z i hi)
          have h2 : |r⁻¹ * z i| ≤ 1 := by
            rw [abs_mul, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one]; exact h1
          exact abs_le.1 h2
        · simp [hzero i (not_lt.1 hi)]
      · show wmsS φs _ = 0
        rw [hSs, hz, smul_zero]
      · show wmsM φs _ y = 0
        rw [hMl, hzy, mul_zero]
      · show wmsN φs _ = 1
        rw [wms_N_smul, inv_pow, hr2, inv_mul_cancel₀ hpos.ne']
    · rw [hMl, hMr, ← hr2]; ring
  by_cases hne : K.Nonempty
  · obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn hne (wms_Q_cont φs).continuousOn
    rw [hKdef] at hz0
    have hz0S : wmsS φs z0 = 0 := hz0.1.1.2
    have hz0B : wmsM φs z0 y = 0 := hz0.1.2
    have hz0N : wmsN φs z0 = 1 := hz0.2
    have hm : wmsM φs z0 z0 < 0 := by
      refine lt_of_le_of_ne (hneg z0 hz0S hz0B) fun h => ?_
      have := hstrict z0 hz0S hz0B h
      rw [hz0N] at this; norm_num at this
    refine ⟨-wmsM φs z0 z0, by linarith, ?_⟩
    intro z hzero hz hzy
    rcases (wms_N_nonneg φs z).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; linarith [hneg z hz hzy]
    · obtain ⟨huK, hQu⟩ := hnorm z hzero hz hzy hpos
      have hle := isMaxOn_iff.mp hmax _ huK
      rw [hQu] at hle
      have h3 := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h3
      linarith
  · refine ⟨1, one_pos, ?_⟩
    intro z hzero hz hzy
    rcases (wms_N_nonneg φs z).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; linarith [hneg z hz hzy]
    · exact (hne ⟨_, (hnorm z hzero hz hzy hpos).1⟩).elim

/-! ### Main theorems -/

/-- **Quantitative Minkowski inequality for polygons (stability of SF-09.1/SF-09.6).** For
admissible facet angles and a closed `y` with `Q(y) > 0` there is `c > 0` such that every closed
length vector `x` on the same angles (lengths of any sign) satisfies
`c ∑ᵢ (Q(y) xᵢ − B(x,y) yᵢ)² ≤ Q(y) (B(x,y)² − Q(x) Q(y))`. -/
theorem wulff_polygon_minkowski_stability (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hY : wulffPolyYSum T = 0)
    (hW : 0 < wulffPolyMixed (wulffPolyDiagY T)) :
    ∃ c : ℝ, 0 < c ∧ ∀ T' : List (ℝ × ℝ × ℝ),
      T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      wulffPolyXSum T' = 0 →
      c * (T'.map fun t => (wulffPolyMixed (wulffPolyDiagY T) * t.2.1 -
          wulffPolyMixed T' * t.2.2) ^ 2).sum ≤
        wulffPolyMixed (wulffPolyDiagY T) *
          (wulffPolyMixed T' ^ 2 - wulffPolyMixed (wulffPolyDiagX T') *
            wulffPolyMixed (wulffPolyDiagY T)) := by
  obtain ⟨φs, hφ⟩ : ∃ φs : List ℝ, φs = T.map Prod.fst := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → ℝ, y = fun i => (T.getD i 0).2.2 := ⟨_, rfl⟩
  have hT : T = wmsL φs (fun i => (T.getD i 0).2.1) y := by
    rw [hφ, hydef]; exact wms_rep T T rfl
  have hTlen : T.length = φs.length := by rw [hφ, List.length_map]
  rw [← hφ] at hA
  have hY' : wmsS φs y = 0 := by rw [← wms_ysum φs (fun i => (T.getD i 0).2.1) y, ← hT]; exact hY
  have hQ : wulffPolyMixed (wulffPolyDiagY T) = wmsM φs y y := by
    show _ = wulffPolyMixed (wmsL φs y y)
    rw [← wms_diagY φs (fun i => (T.getD i 0).2.1) y, ← hT]
  rw [hQ] at hW ⊢
  obtain ⟨c, hc, hcore⟩ := wms_core φs y hA hY' hW
  refine ⟨c, hc, fun T' hmap hX => ?_⟩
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
  have := hcore _ hzero hzS hzy
  rw [hzz] at this
  linarith

/-- **Deficit controls the reduced lengths and the rearrangement gap (stability for closed
walks).** Let `W` be the vertex hull of an admissible convex closed Wulff polygon of positive
area. There is `c > 0` such that for every closed walk `L` with nonnegative lengths and arbitrary
edge directions there are facet lengths `xᵢ ≥ 0` on the facet list of `W` (closed) with
`E_W(L) = B(x,y)`, `2A(L) ≤ Q(x)`, and, writing `D = E_W(L)² − 2A(L)·2|W|`,
`c ∑ᵢ (2|W| xᵢ − E_W(L) yᵢ)² ≤ 2|W| D` and `2|W| (Q(x) − 2A(L)) ≤ D`. -/
theorem wulff_walk_deficit_stability (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (W : Set (ℝ × ℝ)) (hWdef : W = convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 →
      ∃ T' : List (ℝ × ℝ × ℝ),
        T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) ∧
        (∀ t ∈ T', 0 ≤ t.2.1) ∧ wulffPolyXSum T' = 0 ∧
        wulffWalkSetEnergy W L = wulffPolyMixed T' ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffPolyEdgesX T') ∧
        c * (T'.map fun t => (2 * (volume W).toReal * t.2.1 -
            wulffWalkSetEnergy W L * t.2.2) ^ 2).sum ≤
          2 * (volume W).toReal * (wulffWalkSetEnergy W L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal)) ∧
        2 * (volume W).toReal * (wulffPolyShoelace v (wulffPolyEdgesX T') -
            wulffPolyShoelace v (wulffWalkEdges L)) ≤
          wulffWalkSetEnergy W L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) := by
  have hSQ : wulffPolyShoelace w (wulffPolyEdgesY T) = wulffPolyMixed (wulffPolyDiagY T) := by
    rw [edgesY_eq, wulffPolyShoelace_eq_mixed w _ (by rw [xsum_diagY]; exact hY), diagX_diagY]
  have hQ : 0 < wulffPolyMixed (wulffPolyDiagY T) := by rw [← hSQ]; exact hpos
  have hvol : 2 * (volume W).toReal = wulffPolyMixed (wulffPolyDiagY T) := by
    rw [hWdef, wulff_polygon_volume_eq w T hA hy hY hpos,
      ENNReal.toReal_ofReal (div_pos hpos two_pos).le, hSQ]
    ring
  obtain ⟨c, hc, hstab⟩ := wulff_polygon_minkowski_stability T hA hY hQ
  refine ⟨c, hc, fun v L hL hcl => ?_⟩
  obtain ⟨L', hdir', hnn', hsum', harea', hen'⟩ := wulff_walk_facet_reduction w T hA hy hY L v hL
  set T' := T.map fun t => (t.1, wulffWalkLength L' t.1, t.2.2) with hT'def
  have hmap : T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) := by
    simp [hT'def, List.map_map, Function.comp_def]
  have hA' : WulffPolyAngles (T'.map Prod.fst) := by
    simpa [hT'def, List.map_map, Function.comp_def] using hA
  have hdirT : ∀ e ∈ L', ∃ t ∈ T', wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨t, ht, he1⟩ := hdir' e he
    exact ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, by rw [he1]⟩
  have hlen : ∀ t ∈ T', wulffWalkLength L' t.1 = t.2.1 := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    rfl
  obtain ⟨hX', harea2⟩ :=
    wulff_walk_area_le v v T' L' hA' hnn' hdirT hlen (hsum'.trans hcl)
  have hx' : ∀ t ∈ T', 0 ≤ t.2.1 := by
    intro t ht
    rw [← hlen t ht]
    unfold wulffWalkLength
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    split_ifs
    · exact hnn' e he
    · exact le_rfl
  have hY' : wulffPolyYSum T' = 0 := by
    rw [wms_rep T T' hmap, wms_ysum, ← wms_ysum _ (fun i => (T.getD i 0).2.1), ← wms_rep T T rfl]
    exact hY
  have hsupp : ∀ (u : ℝ × ℝ) (S : List (ℝ × ℝ × ℝ)),
      wulffPolySupport u (S.map fun t => (t.1, wulffWalkLength L' t.1, t.2.2)) =
        wulffPolySupport u S := by
    intro u S
    induction S generalizing u with
    | nil => rfl
    | cons s S ih => simp only [List.map_cons, wulffPolySupport, ih]
  have hE : wulffWalkSetEnergy W L = wulffPolyMixed T' := by
    rw [hWdef, ← wulff_halfplanes_eq_convexHull w T hA hy hY,
      wulff_walk_set_energy_eq w T hA hy hY L, ← hen', ← wulffPolyEnergy_eq_mixed w T' hX' hY',
      wulffWalkEnergy, wulffPolyEnergy, hT'def, hsupp]
    simp [List.map_map, Function.comp_def]
  have hQx : wulffPolyShoelace v (wulffPolyEdgesX T') = wulffPolyMixed (wulffPolyDiagX T') :=
    wulffPolyShoelace_eq_mixed v T' hX'
  have hle : wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyMixed (wulffPolyDiagX T') :=
    hQx ▸ harea'.trans harea2
  have hs := hstab T' hmap hX'
  have hsum0 : 0 ≤ (T'.map fun t => (wulffPolyMixed (wulffPolyDiagY T) * t.2.1 -
      wulffPolyMixed T' * t.2.2) ^ 2).sum := List.sum_nonneg fun a ha => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha; positivity
  have hdef : 0 ≤ wulffPolyMixed T' ^ 2 - wulffPolyMixed (wulffPolyDiagX T') *
      wulffPolyMixed (wulffPolyDiagY T) := by
    have h1 : wulffPolyMixed (wulffPolyDiagY T) * 0 ≤ wulffPolyMixed (wulffPolyDiagY T) *
        (wulffPolyMixed T' ^ 2 - wulffPolyMixed (wulffPolyDiagX T') *
          wulffPolyMixed (wulffPolyDiagY T)) := by
      rw [mul_zero]; exact (mul_nonneg hc.le hsum0).trans hs
    exact le_of_mul_le_mul_left h1 hQ
  have hgap := mul_nonneg (mul_nonneg hQ.le hQ.le) (sub_nonneg.2 hle)
  refine ⟨T', hmap, hx', hX', hE, harea'.trans harea2, ?_, ?_⟩
  · rw [hvol, hE]; nlinarith
  · rw [hvol, hE, hQx]; nlinarith

end Coelestis.Surface
