import Coelestis.Surface.WulffCurveLipschitz

/-!
# SF-09 · Wulff inequality for closed absolutely continuous curves; inscribed polygons at equality

**Theory.** Planar Wulff inequality with a general Wulff shape `W` against closed curves whose
coordinates are absolutely continuous. For bounded `W ⊆ ℝ²` with `0 ∈ interior W` and
`γ : ℝ → ℝ²` with `t ↦ (γ t).1` and `t ↦ (γ t).2` absolutely continuous on `[0,1]` and
`γ 0 = γ 1`: `(2A(γ)) · (2|W|) ≤ E_W(γ)²` (`wulff_curve_energy_sq_absCont`), with `|W|` the
Lebesgue measure, `E_W(γ) = ∫₀¹ h_W(γ')` and `2A(γ) = ∫₀¹ γ × γ'` (round 13's `wulffCurveEnergy`,
`wulffCurveArea2`; `γ' = deriv γ`, the a.e. derivative). Integrability of `‖γ'‖` is not assumed:
it follows from absolute continuity. Lipschitz curves (round 15) are a special case
(`wulff_curve_energy_sq_lipschitz_via_absCont`).

**Equality, partial result.** `wulff_curve_eq_mesh`: if equality `(2A(γ))(2|W|) = E_W(γ)²` holds,
then along the uniform inscribed polygons `Pₙ` with vertices `γ(k/n)`
(`wulffCurveMeshEnergy`, `wulffCurveMeshArea2`) both the Jensen defect `E_W(γ) − E_W(Pₙ)` and
the polygonal Wulff deficit `E_W(Pₙ)² − (2A(Pₙ))(2|W|)` tend to `0`. The characterisation of the
equality case (γ traces the boundary of `c + kW`) is not proved here.

**Assumptions.** `W` bounded, `0 ∈ interior W`; both coordinates of `γ` absolutely continuous on
`[0,1]` (Mathlib's `AbsolutelyContinuousOnInterval`); `γ 0 = γ 1`. No simplicity or orientation.

**Not covered.** Merely rectifiable (BV) parametrizations; the equality characterisation; dimension
three.

**Proof sketch.** Round 15's inscribed-polygon argument with the uniform bound `‖g‖ ≤ M` replaced
by integrability of `g`: the area error on a mesh interval is at most `2η∫‖g‖` (`η` the modulus of
continuity of `γ` at mesh `1/n`), so the total error is `2η∫₀¹‖g‖` (`wca_mesh`). FTC for each
absolutely continuous coordinate (`integral_deriv_eq_sub`), `γ` differentiable a.e. because both
coordinates are (`wca_ftc`). At equality, `E_W(Pₙ)² ≥ (2A(Pₙ))(2|W|) ≥ E_W(γ)² − 4η|W|∫‖g‖`
and `E_W(Pₙ) ≤ E_W(γ)` squeeze both defects.

Catalogue: SF-09 (proposed SF-09.17, `wulff_curve_eq_mesh`; helpers unnumbered).

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real NNReal Filter Topology

namespace Coelestis.Surface

open Set MeasureTheory Pointwise Interval

/-- Crystalline energy `∑ₖ h_W(γ(tₖ₊₁) − γ(tₖ))` of the inscribed polygon with vertices
`γ(tₖ)`, `tₖ = k/n`, `k = 0, …, n`. -/
noncomputable def wulffCurveMeshEnergy (W : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, wulffSetSupportVec W (γ (((k + 1 : ℕ) : ℝ) / n) - γ ((k : ℝ) / n))

/-- Twice the signed (shoelace) area `∑ₖ γ(tₖ) × γ(tₖ₊₁)` of the same inscribed polygon. -/
noncomputable def wulffCurveMeshArea2 (γ : ℝ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, wulffPolyCross (γ ((k : ℝ) / n)) (γ (((k + 1 : ℕ) : ℝ) / n))

/-- Interval integrability from a pointwise bound by an interval-integrable function on `(a,b]`. -/
theorem wca_ii_of_le {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {ψ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hψ : IntervalIntegrable ψ volume a b)
    (hm : AEStronglyMeasurable φ (volume.restrict (Ioc a b)))
    (hb : ∀ t ∈ Ioc a b, ‖φ t‖ ≤ ψ t) : IntervalIntegrable φ volume a b := by
  refine IntervalIntegrable.mono_fun' hψ ?_ ?_
  · rw [uIoc_of_le hab]; exact hm
  · rw [uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hb)

/-- Mesh estimate: for any `g` with `γ b − γ a = ∫ₐᵇ g` (and `g` interval integrable) on `[0,1]`,
for every `η > 0` and every fine enough uniform mesh, the inscribed polygon satisfies the polygonal
inequality `h23`, its energy is at most `∫ h_W(g)`, and its area is within `2η∫‖g‖` of
`∫ γ × g`. -/
theorem wca_mesh (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (h0 : (0 : ℝ × ℝ) ∈ W)
    (h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2)
    (γ g : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable g volume a b ∧ γ b - γ a = ∫ s in a..b, g s)
    (hclosed : γ 0 = γ 1) :
    ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N,
      0 ≤ wulffCurveMeshEnergy W γ n ∧
      wulffCurveMeshEnergy W γ n ≤ ∫ t in (0 : ℝ)..1, wulffSetSupportVec W (g t) ∧
      wulffCurveMeshArea2 γ n * (2 * (volume W).toReal) ≤ wulffCurveMeshEnergy W γ n ^ 2 ∧
      |wulffCurveMeshArea2 γ n - ∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (g t)| ≤
        2 * η * ∫ t in (0 : ℝ)..1, ‖g t‖ := by
  obtain ⟨R, hR⟩ := hW.exists_norm_le
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hgi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g volume a b :=
    fun a b ha hab hb => (hftc a b ha hab hb).1
  have hsi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s => wulffSetSupportVec W (g s)) volume a b := by
    intro a b ha hab hb
    have hg := hgi a b ha hab hb
    refine wca_ii_of_le (ψ := fun s => 2 * R * ‖g s‖) hab (hg.norm.const_mul _) ?_
      fun t _ => by rw [Real.norm_eq_abs]; exact wcl_supp_abs_le hR h0 _
    have := hg.1.aestronglyMeasurable
    exact (wcv_supp_continuous hR h0).comp_aestronglyMeasurable this
  have hci : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s => wulffPolyCross (γ s) (g s)) volume a b := by
    intro a b ha hab hb
    have hg := hgi a b ha hab hb
    have hsub : Ioc a b ⊆ Icc 0 1 := fun s hs => ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    have hγm : AEStronglyMeasurable γ (volume.restrict (Ioc a b)) :=
      (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hgm' : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := hg.1.aestronglyMeasurable
    refine wca_ii_of_le (ψ := fun s => 2 * B * ‖g s‖) hab (hg.norm.const_mul _) ?_ ?_
    · show AEStronglyMeasurable (fun s => (γ s).1 * (g s).2 - (γ s).2 * (g s).1) _
      exact (hγm.fst.mul hgm'.snd).sub (hγm.snd.mul hgm'.fst)
    · intro t ht
      rw [Real.norm_eq_abs]
      refine (wcv_cross_abs_le _ _).trans ?_
      have h1 := hB t (hsub ht)
      have := norm_nonneg (γ t)
      have := norm_nonneg (g t)
      nlinarith
  have hunif := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
  intro η hη
  obtain ⟨δ, hδ, hδγ⟩ := hunif η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hnN => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (lt_trans (by positivity) hN) hNn
  have hinv : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hN; nlinarith
  set t : ℕ → ℝ := fun k => (k : ℝ) / n with htdef
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = 1 := div_self hnpos.ne'
  have hstep : ∀ k, t (k + 1) - t k = 1 / n := by
    intro k; simp only [t]; push_cast; ring
  have hmono : ∀ k, t k ≤ t (k + 1) := fun k => by
    linarith [hstep k, (by positivity : (0:ℝ) ≤ 1 / n)]
  have ht0k : ∀ k, 0 ≤ t k := fun k => by simp only [t]; positivity
  have ht1 : ∀ k < n, t (k + 1) ≤ 1 := by
    intro k hk; simp only [t]; rw [div_le_one hnpos]; exact_mod_cast hk
  have hsub : ∀ k < n, Icc (t k) (t (k + 1)) ⊆ Icc 0 1 := fun k hk s hs =>
    ⟨(ht0k k).trans hs.1, hs.2.trans (ht1 k hk)⟩
  set f : ℕ → ℝ × ℝ := fun k => γ (t k) with hfdef
  have hftc' : ∀ k < n, f (k + 1) - f k = ∫ s in t k..t (k + 1), g s := fun k hk =>
    (hftc (t k) (t (k + 1)) (ht0k k) (hmono k) (ht1 k hk)).2
  have hEmesh : wulffCurveMeshEnergy W γ n =
      ∑ k ∈ Finset.range n, wulffSetSupportVec W (f (k + 1) - f k) := rfl
  have hAmesh : wulffCurveMeshArea2 γ n =
      ∑ k ∈ Finset.range n, wulffPolyCross (f k) (f (k + 1)) := rfl
  rw [hEmesh, hAmesh]
  set L : List (ℝ × ℝ) := (List.range' 0 n).map fun k => wcvEntry (f (k + 1) - f k)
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
    rw [Finset.sum_range_sub f n]
    simp only [f, htn, ht0, hclosed, sub_self]
  have hpoly := h23 (f 0) L hLnn hLclosed
  have hS : wulffPolyShoelace (f 0) (wulffWalkEdges L) =
      ∑ k ∈ Finset.range n, wulffPolyCross (f k) (f (k + 1)) := by
    rw [hedges, wcv_shoelace]; simp only [zero_add]
  have hen : wulffWalkSetEnergy W L =
      ∑ k ∈ Finset.range n, wulffSetSupportVec W (f (k + 1) - f k) := by
    rw [wulffWalkSetEnergy, List.map_map]
    rw [show ((fun e : ℝ × ℝ => e.2 * wulffSetSupport W e.1) ∘
        fun k => wcvEntry (f (k + 1) - f k)) = fun k => wulffSetSupportVec W (f (k + 1) - f k)
        from funext fun k => wcv_entry_energy W _]
    rw [wcv_list_sum]; simp only [zero_add]
  have hEn : ∑ k ∈ Finset.range n, wulffSetSupportVec W (f (k + 1) - f k) ≤
      ∫ t in (0 : ℝ)..1, wulffSetSupportVec W (g t) := by
    have hint : ∀ k < n, IntervalIntegrable (fun s => wulffSetSupportVec W (g s)) volume
        (t k) (t (k + 1)) := fun k hk => hsi _ _ (ht0k k) (hmono k) (ht1 k hk)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [ht0, htn] at hsum
    rw [← hsum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [hftc' k hk']
    exact wcl_supp_integral_le hR h0 (hmono k) (hgi _ _ (ht0k k) (hmono k) (ht1 k hk'))
      (hint k hk')
  have hEn0 : 0 ≤ ∑ k ∈ Finset.range n, wulffSetSupportVec W (f (k + 1) - f k) := by
    apply Finset.sum_nonneg
    intro k _
    have := wcv_le_supp hR (f (k + 1) - f k) h0
    simpa [wulffPolyCross] using this
  refine ⟨hEn0, hEn, ?_, ?_⟩
  · rw [← hS, ← hen]; exact hpoly
  have hAint : ∀ k < n, IntervalIntegrable (fun s => wulffPolyCross (γ s) (g s)) volume
      (t k) (t (k + 1)) := fun k hk => hci _ _ (ht0k k) (hmono k) (ht1 k hk)
  have hAsum := intervalIntegral.sum_integral_adjacent_intervals hAint
  rw [ht0, htn] at hAsum
  have hGint : ∀ k < n, IntervalIntegrable (fun s => ‖g s‖) volume (t k) (t (k + 1)) :=
    fun k hk => (hgi _ _ (ht0k k) (hmono k) (ht1 k hk)).norm
  have hGsum := intervalIntegral.sum_integral_adjacent_intervals hGint
  rw [ht0, htn] at hGsum
  have hpiece : ∀ k < n, |wulffPolyCross (f k) (f (k + 1)) -
      ∫ s in t k..t (k + 1), wulffPolyCross (γ s) (g s)| ≤
        2 * η * ∫ s in t k..t (k + 1), ‖g s‖ := by
    intro k hk
    have hgk := hgi _ _ (ht0k k) (hmono k) (ht1 k hk)
    have h1 : wulffPolyCross (f k) (f (k + 1)) =
        ∫ s in t k..t (k + 1), wulffPolyCross (f k) (g s) := by
      rw [← wcv_cross_integral _ hgk, ← hftc' k hk]
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [h1, ← intervalIntegral.integral_sub (wcl_cross_ii _ hgk) (hAint k hk),
      ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (hmono k) ?_ (hgk.norm.const_mul _)
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hsI : s ∈ Icc (t k) (t (k + 1)) := ⟨hs.1.le, hs.2⟩
    have hs01 := hsub k hk hsI
    have htk01 := hsub k hk ⟨le_rfl, hmono k⟩
    have hd : dist s (t k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hstep k, hs.2]
    have hγd := hδγ s hs01 (t k) htk01 hd
    rw [dist_eq_norm] at hγd
    have hnorm : ‖f k - γ s‖ ≤ η := by
      rw [← norm_neg]; simp only [f, neg_sub]; exact hγd.le
    have heq : wulffPolyCross (f k) (g s) - wulffPolyCross (γ s) (g s) =
        wulffPolyCross (f k - γ s) (g s) := by
      simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [heq, Real.norm_eq_abs]
    refine (wcv_cross_abs_le _ _).trans ?_
    have := norm_nonneg (f k - γ s)
    have := norm_nonneg (g s)
    nlinarith
  rw [← hAsum, ← hGsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)

/-- Core inequality from the mesh estimate (`η → 0`). -/
theorem wca_core (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (h0 : (0 : ℝ × ℝ) ∈ W)
    (h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2)
    (γ g : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable g volume a b ∧ γ b - γ a = ∫ s in a..b, g s)
    (hclosed : γ 0 = γ 1) :
    (∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (g t)) * (2 * (volume W).toReal) ≤
      (∫ t in (0 : ℝ)..1, wulffSetSupportVec W (g t)) ^ 2 := by
  set V := (volume W).toReal with hVdef
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set G := ∫ t in (0 : ℝ)..1, ‖g t‖ with hGdef
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := ε / (4 * G * V + 1)
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := wca_mesh W hW h0 h23 γ g hcont hftc hclosed η hη
  obtain ⟨h1, h2, h3, h4⟩ := hN N le_rfl
  rw [← hVdef] at h3
  rw [← hGdef] at h4
  have hle : η * (4 * G * V) ≤ ε := by
    simp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hA := (abs_le.1 h4).1
  have hsq := pow_le_pow_left₀ h1 h2 2
  have := mul_le_mul_of_nonneg_right (show (∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (g t)) ≤
    wulffCurveMeshArea2 γ N + 2 * η * G by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * V)
  nlinarith

/-- `γ` is differentiable at a.e. `t ∈ [a,b]` when both coordinates are absolutely continuous. -/
theorem wca_ae_diff {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) a b)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) a b) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ γ t := by
  filter_upwards [h1.ae_differentiableAt, h2.ae_differentiableAt] with t d1 d2 ht
  exact (d1 ht).prodMk (d2 ht)

/-- FTC for a curve with absolutely continuous coordinates on `[0,1]`: for `0 ≤ a ≤ b ≤ 1`,
`deriv γ` is interval integrable on `[a,b]` and `γ b − γ a = ∫ₐᵇ deriv γ`. -/
theorem wca_ftc {γ : ℝ → ℝ × ℝ}
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (deriv γ) volume a b ∧ γ b - γ a = ∫ s in a..b, deriv γ s := by
  have hsub : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab, uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]; exact Icc_subset_Icc ha hb
  have k1 := h1.mono hsub
  have k2 := h2.mono hsub
  have hdiff := wca_ae_diff k1 k2
  have k1' : AbsolutelyContinuousOnInterval (fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ) (γ t)) a b := by
    simpa using k1
  have k2' : AbsolutelyContinuousOnInterval (fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ) (γ t)) a b := by
    simpa using k2
  have hdL : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ) (t : ℝ), DifferentiableAt ℝ γ t →
      deriv (fun s => L (γ s)) t = L (deriv γ t) := fun L t hd =>
    (L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  have hae : (fun t => (deriv (fun s => (ContinuousLinearMap.fst ℝ ℝ ℝ) (γ s)) t, deriv (fun s => (ContinuousLinearMap.snd ℝ ℝ ℝ) (γ s)) t)) =ᵐ[
      volume.restrict (Ι a b)] deriv γ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hdiff] with t ht hts
    have hd := ht (uIoc_subset_uIcc hts)
    rw [hdL (ContinuousLinearMap.fst ℝ ℝ ℝ) t hd, hdL (ContinuousLinearMap.snd ℝ ℝ ℝ) t hd]
    simp
  have hint : IntervalIntegrable (deriv γ) volume a b := by
    have i1 : IntegrableOn (deriv fun s => ContinuousLinearMap.fst ℝ ℝ ℝ (γ s)) (Ι a b) volume :=
      intervalIntegrable_iff.1 k1'.intervalIntegrable_deriv
    have i2 : IntegrableOn (deriv fun s => ContinuousLinearMap.snd ℝ ℝ ℝ (γ s)) (Ι a b) volume :=
      intervalIntegrable_iff.1 k2'.intervalIntegrable_deriv
    have i12 : IntegrableOn (fun t => (deriv (fun s => ContinuousLinearMap.fst ℝ ℝ ℝ (γ s)) t,
        deriv (fun s => ContinuousLinearMap.snd ℝ ℝ ℝ (γ s)) t)) (Ι a b) volume :=
      Integrable.prodMk i1 i2
    have i3 : IntegrableOn (deriv γ) (Ι a b) volume := Integrable.congr i12 hae
    exact intervalIntegrable_iff.2 i3
  have comp : ∀ L : (ℝ × ℝ) →L[ℝ] ℝ, AbsolutelyContinuousOnInterval (fun t => L (γ t)) a b →
      L (γ b) - L (γ a) = L (∫ s in a..b, deriv γ s) := by
    intro L hac
    rw [← hac.integral_deriv_eq_sub, ← L.intervalIntegral_comp_comm hint]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hdiff] with t ht hts
    exact hdL L t (ht (uIoc_subset_uIcc hts))
  have e1 := comp (ContinuousLinearMap.fst ℝ ℝ ℝ) k1'
  have e2 := comp (ContinuousLinearMap.snd ℝ ℝ ℝ) k2'
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e1 e2
  exact ⟨hint, Prod.ext (by rw [Prod.fst_sub]; exact e1) (by rw [Prod.snd_sub]; exact e2)⟩

theorem wca_continuousOn {γ : ℝ → ℝ × ℝ}
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) : ContinuousOn γ (Icc 0 1) := by
  have := h1.continuousOn.prodMk h2.continuousOn
  rwa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at this

/-- **Wulff inequality for closed absolutely continuous curves (SF-09, proposed SF-09.17).** For
bounded `W` with `0 ∈ interior W` and `γ : ℝ → ℝ²` whose coordinates are absolutely continuous on
`[0,1]`, with `γ 0 = γ 1`: `(2A(γ)) · (2|W|) ≤ E_W(γ)²`, where `E_W(γ) = ∫₀¹ h_W(γ')`,
`2A(γ) = ∫₀¹ γ × γ'`, `γ' = deriv γ` (the a.e. derivative) and `|W|` is the Lebesgue measure. -/
theorem wulff_curve_energy_sq_absCont (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 :=
  wca_core W hW (interior_subset h0)
    (fun v L hL hc => wulff_body_volume_energy_sq W hW h0 v L hL hc) γ (deriv γ)
    (wca_continuousOn h1 h2) (wca_ftc h1 h2) hclosed

/-- Lipschitz on `[0,1]` implies both coordinates absolutely continuous on `[0,1]`. -/
theorem wca_absCont_of_lipschitz {γ : ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K γ (Icc 0 1)) :
    AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 := by
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hlip
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).lipschitzWith.comp_lipschitzOnWith
      hlip).absolutelyContinuousOnInterval,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).lipschitzWith.comp_lipschitzOnWith
      hlip).absolutelyContinuousOnInterval⟩

/-- Round 15's `wulff_curve_energy_sq_lipschitz` (Lipschitz curves) recovered as a corollary of SF-09.17. -/
theorem wulff_curve_energy_sq_lipschitz_via_absCont (W : Set (ℝ × ℝ))
    (hW : Bornology.IsBounded W) (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ) (K : ℝ≥0)
    (hlip : LipschitzOnWith K γ (Icc 0 1)) (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 :=
  wulff_curve_energy_sq_absCont W hW h0 γ (wca_absCont_of_lipschitz hlip).1
    (wca_absCont_of_lipschitz hlip).2 hclosed

/-- **Equality forces asymptotically extremal inscribed polygons (SF-09, unnumbered `wulff_curve_eq_mesh`).**
Hypotheses of SF-09.17 and equality `(2A(γ))(2|W|) = E_W(γ)²`. Then for the uniform inscribed
polygons `Pₙ` (vertices `γ(k/n)`): the Jensen defect `E_W(γ) − E_W(Pₙ)` and the polygonal Wulff
deficit `E_W(Pₙ)² − (2A(Pₙ))(2|W|)` both tend to `0` as `n → ∞`. -/
theorem wulff_curve_eq_mesh (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hclosed : γ 0 = γ 1)
    (heq : wulffCurveArea2 γ * (2 * (volume W).toReal) = wulffCurveEnergy W γ ^ 2) :
    Tendsto (fun n => wulffCurveEnergy W γ - wulffCurveMeshEnergy W γ n) atTop (𝓝 0) ∧
    Tendsto (fun n => wulffCurveMeshEnergy W γ n ^ 2 -
      wulffCurveMeshArea2 γ n * (2 * (volume W).toReal)) atTop (𝓝 0) := by
  set V := (volume W).toReal with hVdef
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set G := ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ with hGdef
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have mesh := wca_mesh W hW (interior_subset h0)
    (fun v L hL hc => wulff_body_volume_energy_sq W hW h0 v L hL hc) γ (deriv γ)
    (wca_continuousOn h1 h2) (wca_ftc h1 h2) hclosed
  -- For `η > 0` and fine meshes: both defects are in `[0, 4ηGV]`, the first after squaring.
  have bound : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N,
      0 ≤ wulffCurveEnergy W γ - wulffCurveMeshEnergy W γ n ∧
      (wulffCurveEnergy W γ - wulffCurveMeshEnergy W γ n) ^ 2 ≤ η * (4 * G * V) ∧
      0 ≤ wulffCurveMeshEnergy W γ n ^ 2 - wulffCurveMeshArea2 γ n * (2 * V) ∧
      wulffCurveMeshEnergy W γ n ^ 2 - wulffCurveMeshArea2 γ n * (2 * V) ≤
        η * (4 * G * V) := by
    intro η hη
    obtain ⟨N, hN⟩ := mesh η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨e0, e1, e2, e3⟩ := hN n hn
    rw [← hVdef] at e2
    rw [← hGdef] at e3
    have e3' : |wulffCurveMeshArea2 γ n - wulffCurveArea2 γ| ≤ 2 * η * G := e3
    have hE : wulffCurveMeshEnergy W γ n ≤ wulffCurveEnergy W γ := e1
    have hA := abs_le.1 e3'
    have hmul := mul_le_mul_of_nonneg_right (show wulffCurveArea2 γ -
      wulffCurveMeshArea2 γ n ≤ 2 * η * G by linarith) (by positivity : (0 : ℝ) ≤ 2 * V)
    have hsq := pow_le_pow_left₀ e0 hE 2
    have hprod := mul_nonneg e0 (sub_nonneg.2 hE)
    refine ⟨by linarith, ?_, by linarith, ?_⟩
    · nlinarith
    · nlinarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := bound (ε ^ 2 / (4 * G * V + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨b0, b1, -, -⟩ := hN n hn
    have hle : ε ^ 2 / (4 * G * V + 1) * (4 * G * V) < ε ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg b0]
    nlinarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := bound (ε / (4 * G * V + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨-, -, b2, b3⟩ := hN n hn
    have hle : ε / (4 * G * V + 1) * (4 * G * V) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg b2]
    linarith

end Coelestis.Surface
