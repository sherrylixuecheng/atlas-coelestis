import Coelestis.Surface.WulffCurve
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# SF-09 · Sharpness of the curve Wulff inequality: the Wulff polygon as a closed C¹ curve

**Theory.** Planar Wulff construction. SF-09.15 (`wulff_curve_energy_sq`) gives
`E_W(γ)² ≥ 4 |W| A(γ)` for every closed C¹ curve `γ` and bounded `W` with `0 ∈ interior W`. This
module shows that the bound is attained by the boundary of `W` itself when `W` is a convex polygon,
so it is the minimum of the Wulff energy among closed C¹ curves of prescribed signed area.

**Setting.** `W = convexHull {vertices}` of an admissible convex closed polygon (rounds 6–12):
facet angles `T.map Prod.fst` admissible (`WulffPolyAngles`), lengths `yᵢ ≥ 0`, `∑ yᵢ dᵢ = 0`,
positive shoelace sum. Edge vectors `eⱼ = yⱼ dⱼ` (`wulffPolyEdgesY T`), first vertex `w`,
`m = |T|` edges, vertex `pⱼ = w + e₀ + ⋯ + eⱼ₋₁`.

**Curve.** Speed profile: `ρ(u) = 6 max(0, u − u²)` (`wulffBump`), `σ(u) = ∫₀ᵘ ρ`
(`wulffStep`; `σ = 0` on `(−∞, 0]`, `σ = 1` on `[1, ∞)`). The curve is
`γ(t) = w + ∑ⱼ σ(mt − j) eⱼ` (`wulffPolyCurve`), with velocity `γ'(t) = ∑ⱼ m ρ(mt − j) eⱼ`
(`wulffPolyCurveVel`), defined and continuous on all of `ℝ`. On `[j/m, (j+1)/m]` it runs along
edge `j` from `pⱼ` to `pⱼ₊₁` (`wpc_trace`), counterclockwise, with velocity vanishing at the
vertices, so `γ'` is continuous.

**Results.**
* `wulff_curve_polygon_eq` (unnumbered): `γ` satisfies every hypothesis of SF-09.15
  (continuous on `[0,1]`, `HasDerivAt γ (γ' t) t` on `(0,1)`, `γ'` continuous on `[0,1]`,
  `γ 0 = γ 1`), `2A(γ) = 2|W|`, `E_W(γ) = 2|W|`, hence `(2A(γ))(2|W|) = E_W(γ)²`, i.e.
  `E_W(γ)² = 4 |W| A(γ)` with `A(γ) = |W|` (Lebesgue measure).
* `wulff_curve_polygon_isLeast` (proposed SF-09.16): with also `0 ∈ interior W`, for every
  `k ≥ 0` the least Wulff energy of a closed C¹ curve with `2A(γ) = k² · 2|W|` is `k · 2|W|`,
  attained by the scaled Wulff curve `t ↦ k γ(t)`.

**Assumptions.** Exactly the polygon hypotheses above; `0 ∈ interior W` only for the minimality
statement (it is the hypothesis of SF-09.15). No new reference.

**Not covered.** Non-polygonal `W` (curved Wulff shapes); uniqueness of minimizers among curves
(equality case of SF-09.15); non-C¹ curves; dimension three.

**Proof sketch.** At each time at most one edge is active (`wpc_active`), and while edge `i` is
active `γ(t) = pᵢ + σ(mt − i) eᵢ` (`wpc_split`). Hence pointwise
`γ × γ' = ∑ⱼ m ρ(mt − j) (pⱼ × eⱼ)`, and `h_W(γ') = ` the same sum because
`h_W(c eⱼ) = c (pⱼ × eⱼ)` for `c ≥ 0` (support number of facet `j`: `wulff_support_fn_facet`,
`wulff_support_fn_eq_sSup`, `wulff_halfplanes_eq_convexHull`). That sum is the derivative of
`∑ⱼ σ(mt − j)(pⱼ × eⱼ)`, so both integrals equal `∑ⱼ pⱼ × eⱼ`, the shoelace sum, which is
`2|W|` by `wulff_polygon_volume_eq` (`wulff_polygon_volume_eq`). Scaling by `k` multiplies `2A` by `k²` and `E_W`
by `k`; the lower bound is SF-09.15 with `E_W ≥ 0` (`0 ∈ W`).

Catalogue: SF-09 (unnumbered `wulff_curve_polygon_eq`, SF-09.16; helpers unnumbered).

-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Pointwise

/-! ### Speed profile -/

/-- Bump `ρ(u) = 6 · max(0, u − u²)`: continuous, nonnegative, zero outside `(0, 1)`. -/
noncomputable def wulffBump (u : ℝ) : ℝ := 6 * max 0 (u - u ^ 2)

/-- Step `σ(u) = ∫₀ᵘ ρ`: `σ = 0` on `(−∞, 0]`, `σ = 1` on `[1, ∞)`, `σ' = ρ`. -/
noncomputable def wulffStep (u : ℝ) : ℝ := ∫ x in (0 : ℝ)..u, wulffBump x

/-- Curve through the polygon with first vertex `v` and edge vectors `E` (`m` edges): on
`[j/m, (j+1)/m]` it runs along edge `j` as `p_j + σ(mt − j) e_j`. -/
noncomputable def wulffPolyCurve (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  v + ∑ j ∈ Finset.range E.length, wulffStep (E.length * t - j) • E.getD j 0

/-- Velocity of `wulffPolyCurve`: `∑ⱼ m ρ(mt − j) eⱼ`. -/
noncomputable def wulffPolyCurveVel (E : List (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  ∑ j ∈ Finset.range E.length, (wulffBump (E.length * t - j) * E.length) • E.getD j 0

theorem wpc_bump_cont : Continuous wulffBump := by
  unfold wulffBump; fun_prop

theorem wpc_bump_nonneg (u : ℝ) : 0 ≤ wulffBump u :=
  mul_nonneg (by norm_num) (le_max_left _ _)

theorem wpc_bump_zero {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) : wulffBump u = 0 := by
  unfold wulffBump
  have h : u - u ^ 2 ≤ 0 := by rcases hu with hu | hu <;> nlinarith
  rw [max_eq_left h, mul_zero]

theorem wpc_bump_ne {u : ℝ} (h : wulffBump u ≠ 0) : 0 < u ∧ u < 1 := by
  by_contra hc
  apply h
  apply wpc_bump_zero
  by_cases h0 : u ≤ 0
  · exact Or.inl h0
  · exact Or.inr (by push Not at hc h0; exact hc h0)

theorem wpc_step_deriv (u : ℝ) : HasDerivAt wulffStep (wulffBump u) u :=
  (intervalIntegral.integral_hasStrictDerivAt_right (wpc_bump_cont.intervalIntegrable _ _)
    (wpc_bump_cont.stronglyMeasurableAtFilter volume _) wpc_bump_cont.continuousAt).hasDerivAt

theorem wpc_step_of_nonpos {u : ℝ} (hu : u ≤ 0) : wulffStep u = 0 := by
  unfold wulffStep
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro x hx
  rw [uIcc_of_ge hu] at hx
  exact wpc_bump_zero (Or.inl hx.2)

theorem wpc_bump_int : ∫ x in (0 : ℝ)..1, wulffBump x = 1 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * (x - x ^ 2)) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
    convert h using 1
    norm_num
    ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => 6 * (x - x ^ 2)) ?_, hF]
  · norm_num
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [wulffBump]
  rw [max_eq_right (by nlinarith [hx.1, hx.2])]

theorem wpc_step_of_ge {u : ℝ} (hu : 1 ≤ u) : wulffStep u = 1 := by
  unfold wulffStep
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (wpc_bump_cont.intervalIntegrable _ _) (wpc_bump_cont.intervalIntegrable _ _), wpc_bump_int,
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro x hx
  rw [uIcc_of_le hu] at hx
  exact wpc_bump_zero (Or.inr hx.1)

theorem wpc_step_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ wulffStep u ∧ wulffStep u ≤ 1 := by
  refine ⟨intervalIntegral.integral_nonneg h0 fun x _ => wpc_bump_nonneg x, ?_⟩
  have h := intervalIntegral.integral_interval_sub_left
    (wpc_bump_cont.intervalIntegrable (μ := volume) 0 1)
    (wpc_bump_cont.intervalIntegrable (μ := volume) 0 u)
  have h2 : 0 ≤ ∫ x in u..1, wulffBump x :=
    intervalIntegral.integral_nonneg h1 fun x _ => wpc_bump_nonneg x
  unfold wulffStep
  rw [wpc_bump_int] at h
  linarith

/-! ### Lists of edges -/

theorem wpc_getD_sum : ∀ (E : List (ℝ × ℝ)) (j : ℕ),
    ∑ k ∈ Finset.range j, E.getD k 0 = (E.take j).sum
  | [], j => by simp
  | e :: E, 0 => by simp
  | e :: E, j + 1 => by
    rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [wpc_getD_sum E j, add_comm]

theorem wpc_shoelace : ∀ (v : ℝ × ℝ) (E : List (ℝ × ℝ)),
    wulffPolyShoelace v E = ∑ i ∈ Finset.range E.length,
      wulffPolyCross (v + (E.take i).sum) (E.getD i 0)
  | v, [] => by simp [wulffPolyShoelace]
  | v, e :: E => by
    rw [wulffPolyShoelace, wpc_shoelace (v + e) E, List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ, List.getD_cons_zero,
      List.take_zero, List.sum_nil, add_zero]
    rw [add_comm (wulffPolyCross v (v + e))]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [add_assoc]
    · simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]; ring

/-- On `[i, i+1]` (in the time `s = mt`) only edge `i` moves. -/
theorem wpc_split (E : List (ℝ × ℝ)) (s : ℝ) (i : ℕ) (hi : i < E.length) (h1 : (i : ℝ) ≤ s)
    (h2 : s ≤ i + 1) :
    ∑ j ∈ Finset.range E.length, wulffStep (s - j) • E.getD j 0 =
      (E.take i).sum + wulffStep (s - i) • E.getD i 0 := by
  obtain ⟨r, hr⟩ : ∃ r, E.length = i + 1 + r := ⟨E.length - (i + 1), by omega⟩
  rw [hr, Finset.sum_range_add, Finset.sum_range_succ, ← wpc_getD_sum]
  have hA : ∑ j ∈ Finset.range i, wulffStep (s - j) • E.getD j 0 =
      ∑ j ∈ Finset.range i, E.getD j 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [wpc_step_of_ge (by linarith), one_smul]
  have hB : ∑ k ∈ Finset.range r, wulffStep (s - ↑(i + 1 + k)) • E.getD (i + 1 + k) 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [wpc_step_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
      zero_smul]
  rw [hA, hB, add_zero]

/-- At each time at most one edge is active. -/
theorem wpc_active (m : ℕ) (hm : 0 < m) (s : ℝ) :
    ∃ i < m, ∀ j < m, j ≠ i → wulffBump (s - j) = 0 := by
  by_cases h : ∃ i < m, wulffBump (s - i) ≠ 0
  · obtain ⟨i, him, hi⟩ := h
    refine ⟨i, him, fun j _ hji => ?_⟩
    by_contra hj
    obtain ⟨a1, a2⟩ := wpc_bump_ne hi
    obtain ⟨b1, b2⟩ := wpc_bump_ne hj
    have h1 : (i : ℝ) < j + 1 := by linarith
    have h2 : (j : ℝ) < i + 1 := by linarith
    have h1' : i < j + 1 := by exact_mod_cast h1
    have h2' : j < i + 1 := by exact_mod_cast h2
    omega
  · push Not at h
    exact ⟨0, hm, fun j hj _ => h j hj⟩

/-! ### Regularity and closedness -/

theorem wpc_hasDerivAt (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (t : ℝ) :
    HasDerivAt (wulffPolyCurve v E) (wulffPolyCurveVel E t) t := by
  unfold wulffPolyCurve wulffPolyCurveVel
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  have h : HasDerivAt (fun x : ℝ => (E.length : ℝ) * x - j) (E.length : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (E.length : ℝ)).sub_const (j : ℝ)
  exact ((wpc_step_deriv ((E.length : ℝ) * t - j)).comp t h).smul_const (E.getD j 0)

theorem wpc_vel_cont (E : List (ℝ × ℝ)) : Continuous (wulffPolyCurveVel E) := by
  unfold wulffPolyCurveVel
  exact continuous_finsetSum _ fun j _ =>
    ((wpc_bump_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
      continuous_const).smul continuous_const

theorem wpc_start (v : ℝ × ℝ) (E : List (ℝ × ℝ)) : wulffPolyCurve v E 0 = v := by
  unfold wulffPolyCurve
  rw [Finset.sum_eq_zero fun j _ => by
    rw [wpc_step_of_nonpos (by rw [mul_zero, zero_sub, neg_nonpos]; exact Nat.cast_nonneg j),
      zero_smul], add_zero]

theorem wpc_end (v : ℝ × ℝ) (E : List (ℝ × ℝ)) : wulffPolyCurve v E 1 = v + E.sum := by
  unfold wulffPolyCurve
  rw [Finset.sum_congr rfl fun j hj => by
    rw [wpc_step_of_ge (by
      have : (j : ℝ) + 1 ≤ E.length := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      linarith), one_smul], wpc_getD_sum, List.take_length]

/-- Trace: for `i ≤ mt ≤ i + 1` the curve lies on the segment from vertex `i` to vertex `i + 1`. -/
theorem wpc_trace (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (i : ℕ) (hi : i < E.length) (t : ℝ)
    (h1 : (i : ℝ) ≤ E.length * t) (h2 : E.length * t ≤ i + 1) :
    wulffPolyCurve v E t ∈ segment ℝ (v + (E.take i).sum) (v + (E.take (i + 1)).sum) := by
  obtain ⟨s0, s1⟩ := wpc_step_mem (u := E.length * t - i) (by linarith) (by linarith)
  refine ⟨1 - wulffStep (E.length * t - i), wulffStep (E.length * t - i), by linarith, s0,
    by ring, ?_⟩
  unfold wulffPolyCurve
  rw [wpc_split E _ i hi h1 h2, List.sum_take_succ _ _ hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  ext <;> simp <;> ring

/-! ### Area and energy -/

theorem wpc_integral (m : ℕ) (c : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range m, (wulffBump (m * t - j) * m) * c j =
      ∑ j ∈ Finset.range m, c j := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => ∑ j ∈ Finset.range m, wulffStep (m * t - j) * c j)
        (∑ j ∈ Finset.range m, (wulffBump (m * t - j) * m) * c j) t := by
    intro t _
    apply HasDerivAt.fun_sum
    intro j _
    have h : HasDerivAt (fun x : ℝ => (m : ℝ) * x - j) (m : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).sub_const (j : ℝ)
    exact ((wpc_step_deriv ((m : ℝ) * t - j)).comp t h).mul_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; unfold wulffBump; fun_prop)]
  rw [Finset.sum_congr rfl fun j hj => by
      rw [wpc_step_of_ge (by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        linarith), one_mul],
    Finset.sum_eq_zero (f := fun j : ℕ => wulffStep ((m : ℝ) * 0 - j) * c j) fun j _ => by
      show wulffStep ((m : ℝ) * 0 - j) * c j = 0
      rw [wpc_step_of_nonpos (by rw [mul_zero, zero_sub, neg_nonpos]; exact Nat.cast_nonneg j),
        zero_mul], sub_zero]

theorem wpc_vel_single (E : List (ℝ × ℝ)) (t : ℝ) (i : ℕ) (hi : i < E.length)
    (hz : ∀ j < E.length, j ≠ i → wulffBump (E.length * t - j) = 0) (c : ℕ → ℝ) :
    wulffPolyCurveVel E t = (wulffBump (E.length * t - i) * E.length) • E.getD i 0 ∧
    ∑ j ∈ Finset.range E.length, (wulffBump (E.length * t - j) * E.length) * c j =
      (wulffBump (E.length * t - i) * E.length) * c i := by
  constructor
  · unfold wulffPolyCurveVel
    refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)
    rw [hz j (Finset.mem_range.mp hj) hji, zero_mul, zero_smul]
  · refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)
    rw [hz j (Finset.mem_range.mp hj) hji, zero_mul, zero_mul]

theorem wpc_cross_eq (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (hE : 0 < E.length) (t : ℝ) :
    wulffPolyCross (wulffPolyCurve v E t) (wulffPolyCurveVel E t) =
      ∑ j ∈ Finset.range E.length, (wulffBump (E.length * t - j) * E.length) *
        wulffPolyCross (v + (E.take j).sum) (E.getD j 0) := by
  obtain ⟨i, hi, hz⟩ := wpc_active E.length hE (E.length * t)
  obtain ⟨hv, hs⟩ := wpc_vel_single E t i hi hz
    (fun j => wulffPolyCross (v + (E.take j).sum) (E.getD j 0))
  rw [hv, hs]
  by_cases ha : wulffBump (E.length * t - i) = 0
  · simp only [ha, zero_mul, zero_smul, wulffPolyCross, Prod.fst_zero, Prod.snd_zero, mul_zero,
      sub_zero]
  · obtain ⟨b1, b2⟩ := wpc_bump_ne ha
    unfold wulffPolyCurve
    rw [wpc_split E _ i hi (by linarith) (by linarith)]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

theorem wpc_supp_eq (W : Set (ℝ × ℝ)) (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (hE : 0 < E.length)
    (hsupp : ∀ j < E.length, ∀ c : ℝ, 0 ≤ c →
      wulffSetSupportVec W (c • E.getD j 0) = c * wulffPolyCross (v + (E.take j).sum) (E.getD j 0))
    (t : ℝ) :
    wulffSetSupportVec W (wulffPolyCurveVel E t) =
      ∑ j ∈ Finset.range E.length, (wulffBump (E.length * t - j) * E.length) *
        wulffPolyCross (v + (E.take j).sum) (E.getD j 0) := by
  obtain ⟨i, hi, hz⟩ := wpc_active E.length hE (E.length * t)
  obtain ⟨hv, hs⟩ := wpc_vel_single E t i hi hz
    (fun j => wulffPolyCross (v + (E.take j).sum) (E.getD j 0))
  rw [hv, hs]
  exact hsupp i hi _ (mul_nonneg (wpc_bump_nonneg _) (Nat.cast_nonneg _))

/-- Area and energy of the polygon curve, given the support function on each edge. -/
theorem wpc_area_energy (W : Set (ℝ × ℝ)) (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (hE : 0 < E.length)
    (hsupp : ∀ j < E.length, ∀ c : ℝ, 0 ≤ c →
      wulffSetSupportVec W (c • E.getD j 0) = c * wulffPolyCross (v + (E.take j).sum) (E.getD j 0)) :
    wulffCurveArea2 (wulffPolyCurve v E) = wulffPolyShoelace v E ∧
      wulffCurveEnergy W (wulffPolyCurve v E) = wulffPolyShoelace v E := by
  have hderiv : deriv (wulffPolyCurve v E) = wulffPolyCurveVel E :=
    funext fun t => (wpc_hasDerivAt v E t).deriv
  rw [wpc_shoelace]
  unfold wulffCurveArea2 wulffCurveEnergy
  rw [hderiv]
  constructor
  · simp only [wpc_cross_eq v E hE]
    exact wpc_integral _ _
  · simp only [wpc_supp_eq W v E hE hsupp]
    exact wpc_integral _ _

/-- `h_S(k u) = k h_S(u)` for `k ≥ 0`. -/
theorem wpc_supp_smul (S : Set (ℝ × ℝ)) (k : ℝ) (hk : 0 ≤ k) (u : ℝ × ℝ) :
    wulffSetSupportVec S (k • u) = k * wulffSetSupportVec S u := by
  unfold wulffSetSupportVec
  have hset : (fun p => wulffPolyCross p (k • u)) '' S =
      k • ((fun p => wulffPolyCross p u) '' S) := by
    rw [← Set.image_smul, Set.image_image]
    congr 1
    funext p
    simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hset, Real.sSup_smul_of_nonneg hk, smul_eq_mul]

/-- Scaling a curve by `k ≥ 0` multiplies twice its area by `k²` and its energy by `k`. -/
theorem wpc_scale (W : Set (ℝ × ℝ)) (γ γ' : ℝ → ℝ × ℝ) (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (k : ℝ) (hk : 0 ≤ k) :
    wulffCurveArea2 (fun t => k • γ t) = k ^ 2 * wulffCurveArea2 γ ∧
      wulffCurveEnergy W (fun t => k • γ t) = k * wulffCurveEnergy W γ := by
  have h1 : deriv γ = γ' := funext fun t => (hd t).deriv
  have h2 : deriv (fun t => k • γ t) = fun t => k • γ' t :=
    funext fun t => ((hd t).const_smul k).deriv
  unfold wulffCurveArea2 wulffCurveEnergy
  rw [h1, h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · congr 1
    funext t
    simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · congr 1
    funext t
    exact wpc_supp_smul W k hk _

/-! ### The Wulff polygon -/

/-- On edge `j` of the Wulff polygon, `h_W(c eⱼ) = c (pⱼ × eⱼ)` for `c ≥ 0` (support number). -/
theorem wpc_poly_supp (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (j : ℕ) (hj : j < (wulffPolyEdgesY T).length) (c : ℝ)
    (hc : 0 ≤ c) :
    wulffSetSupportVec (convexHull ℝ {u | u ∈ wulffPolyVerts w T})
        (c • (wulffPolyEdgesY T).getD j 0) =
      c * wulffPolyCross (w + ((wulffPolyEdgesY T).take j).sum) ((wulffPolyEdgesY T).getD j 0) := by
  have hjT : j < T.length := by simpa [wulffPolyEdgesY] using hj
  have hget : (wulffPolyEdgesY T).getD j 0 = T[j].2.2 • wulffPolyDir T[j].1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    simp [wulffPolyEdgesY]
  have htake : ((wulffPolyEdgesY T).take j).sum = wulffPolyYSum (T.take j) := by
    simp only [wulffPolyEdgesY, wulffPolyYSum, List.map_take]
  have hsplit : T = T.take j ++ T[j] :: T.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hjT, List.take_append_drop]
  rw [hget, smul_smul,
    wulffSetSupportVec_smul_dir _ _ _ (mul_nonneg hc (hy _ (List.getElem_mem hjT))),
    ← wulff_halfplanes_eq_convexHull w T hA hy hY, ← wulff_support_fn_eq_sSup w T hA hy hY,
    wulff_support_fn_facet w T hA hy hY _ _ _ hsplit, htake]
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **Attainment of the curve Wulff inequality by the Wulff polygon (SF-09, unnumbered `wulff_curve_polygon_eq`).**
For an admissible convex closed polygon with first vertex `w`, edge list `T` (`yᵢ ≥ 0`, closed,
positive shoelace sum) and `W` the convex hull of its vertices, the curve
`γ = wulffPolyCurve w (wulffPolyEdgesY T)` tracing `∂W` counterclockwise is a closed C¹ curve in
the sense of SF-09.15 (velocity `wulffPolyCurveVel`), `2A(γ) = 2|W|`, `E_W(γ) = 2|W|`, and
`(2A(γ)) · (2|W|) = E_W(γ)²`: equality in `E_W(γ)² ≥ 4|W|A(γ)`. -/
theorem wulff_curve_polygon_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T)) :
    ContinuousOn (wulffPolyCurve w (wulffPolyEdgesY T)) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (wulffPolyCurve w (wulffPolyEdgesY T))
        (wulffPolyCurveVel (wulffPolyEdgesY T) t) t) ∧
      ContinuousOn (wulffPolyCurveVel (wulffPolyEdgesY T)) (Icc 0 1) ∧
      wulffPolyCurve w (wulffPolyEdgesY T) 0 = wulffPolyCurve w (wulffPolyEdgesY T) 1 ∧
      wulffCurveArea2 (wulffPolyCurve w (wulffPolyEdgesY T)) =
        2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal ∧
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T})
          (wulffPolyCurve w (wulffPolyEdgesY T)) =
        2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal ∧
      wulffCurveArea2 (wulffPolyCurve w (wulffPolyEdgesY T)) *
          (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) =
        wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T})
          (wulffPolyCurve w (wulffPolyEdgesY T)) ^ 2 := by
  have hE : 0 < (wulffPolyEdgesY T).length := by
    rcases T with _ | ⟨t, T⟩
    · simp [WulffPolyAngles] at hA
    · simp [wulffPolyEdgesY]
  have hvol : 2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal =
      wulffPolyShoelace w (wulffPolyEdgesY T) := by
    rw [wulff_polygon_volume_eq w T hA hy hY hpos, ENNReal.toReal_ofReal (by linarith)]
    ring
  obtain ⟨hArea, hEn⟩ := wpc_area_energy _ w _ hE (wpc_poly_supp w T hA hy hY)
  have hsum : (wulffPolyEdgesY T).sum = 0 := hY
  refine ⟨fun t _ => (wpc_hasDerivAt _ _ t).continuousAt.continuousWithinAt,
    fun t _ => wpc_hasDerivAt _ _ t, (wpc_vel_cont _).continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [wpc_start, wpc_end, hsum, add_zero]
  · rw [hArea, hvol]
  · rw [hEn, hvol]
  · rw [hArea, hEn, hvol]
    ring

/-- **Minimum of the Wulff energy among closed C¹ curves of prescribed area (SF-09, proposed
SF-09.16).** For the polygonal Wulff shape `W` of `wulff_curve_polygon_eq` with `0 ∈ interior W` and
`k ≥ 0`, the set of Wulff energies `E_W(γ)` of closed C¹ curves `γ` (in the sense of SF-09.15) with
`2A(γ) = k² · 2|W|` has least element `k · 2|W|`; it is attained by `t ↦ k γ_W(t)`. -/
theorem wulff_curve_polygon_isLeast (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (h0 : (0 : ℝ × ℝ) ∈ interior (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) (k : ℝ)
    (hk : 0 ≤ k) :
    IsLeast {E : ℝ | ∃ γ γ' : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧ ContinuousOn γ' (Icc 0 1) ∧
        γ 0 = γ 1 ∧
        wulffCurveArea2 γ =
          k ^ 2 * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) ∧
        E = wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ}
      (k * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) := by
  obtain ⟨-, -, -, hcl, hAr, hEn, -⟩ := wulff_curve_polygon_eq w T hA hy hY hpos
  have hd := wpc_hasDerivAt w (wulffPolyEdgesY T)
  obtain ⟨hsA, hsE⟩ := wpc_scale (convexHull ℝ {u | u ∈ wulffPolyVerts w T})
    (wulffPolyCurve w (wulffPolyEdgesY T)) (wulffPolyCurveVel (wulffPolyEdgesY T)) hd k hk
  constructor
  · refine ⟨fun t => k • wulffPolyCurve w (wulffPolyEdgesY T) t,
      fun t => k • wulffPolyCurveVel (wulffPolyEdgesY T) t,
      fun t _ => ((hd t).const_smul k).continuousAt.continuousWithinAt,
      fun t _ => (hd t).const_smul k, ((wpc_vel_cont _).const_smul k).continuousOn,
      congrArg (fun p => k • p) hcl, ?_, ?_⟩
    · rw [hsA, hAr]
    · rw [hsE, hEn]
  · rintro _ ⟨γ, γ', hc, hdv, hγ', hclosed, harea, rfl⟩
    have hWb : Bornology.IsBounded (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :=
      ((List.finite_toSet _).isCompact_convexHull ℝ).isBounded
    have hineq := wulff_curve_energy_sq _ hWb h0 γ γ' hc hdv hγ' hclosed
    have hnn : 0 ≤ wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ := by
      obtain ⟨R, hR⟩ := hWb.exists_norm_le
      unfold wulffCurveEnergy
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
      have h := wcv_le_supp hR (deriv γ t) (interior_subset h0)
      simpa [wulffPolyCross] using h
    have hV : 0 ≤ (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal :=
      ENNReal.toReal_nonneg
    rw [harea] at hineq
    have hsq : (k * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) ^ 2 ≤
        wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 := by
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hnn two_ne_zero).mp hsq

end Coelestis.Surface
