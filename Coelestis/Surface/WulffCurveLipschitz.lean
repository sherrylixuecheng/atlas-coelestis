import Coelestis.Surface.WulffCurveSharp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# SF-09 · Wulff inequality for closed Lipschitz curves

**Theory.** Planar Wulff inequality with a general Wulff shape `W` against closed Lipschitz curves.
For bounded `W ⊆ ℝ²` with `0 ∈ interior W` and `γ : ℝ → ℝ²` Lipschitz on `[0,1]` with `γ 0 = γ 1`,
`(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 |W| A(γ)` with `|W|` the Lebesgue measure
(`wulff_curve_energy_sq_lipschitz`).

**Definitions reused.** Energy and area are round 13's `wulffCurveEnergy W γ = ∫₀¹ h_W(deriv γ t)`
and `wulffCurveArea2 γ = ∫₀¹ γ(t) × deriv γ(t)`. Mathlib's `deriv γ t` is the derivative where `γ`
is differentiable at `t` and `0` elsewhere. By Rademacher (`ae_differentiableWithinAt_of_mem_real`)
a Lipschitz `γ` is differentiable at almost every `t ∈ (0,1)`, so `deriv γ` is the a.e. derivative
there and the junk value `0` sits on a null set, which the integrals do not see. Hence no new
definitions: the round-13 C¹ theorem is the special case of Lipschitz curves
(`wcl_lipschitzOn_of_C1`, `wulff_curve_energy_sq_of_C1`).
Piecewise C¹ curves are Lipschitz too (`wcl_lip_glue`), giving
`wulff_curve_energy_sq_piecewise_C1`.

**Assumptions.** `W` bounded, `0 ∈ interior W`. `LipschitzOnWith K γ (Icc 0 1)` for some `K : ℝ≥0`
and `γ 0 = γ 1`. Values of `γ` outside `[0,1]` are irrelevant. No simplicity, orientation or
regularity beyond Lipschitz.

**Not covered.** Absolutely continuous (non-Lipschitz) or merely rectifiable parametrizations;
equality case for curves; dimension three.

**Proof sketch.** Round 13's inscribed-polygon argument done almost everywhere (`wcl_core`, stated
for any `g` with `γ b − γ a = ∫ₐᵇ g` on `[0,1]` and `‖g‖ ≤ M` a.e.). With `g = deriv γ`: the edge
identity is FTC for absolutely continuous functions applied to `L ∘ γ` for each coordinate functional
`L` (`wcl_ftc`; Lipschitz ⇒ absolutely continuous); `‖deriv γ‖ ≤ K` on `(0,1)`
(`norm_deriv_le_of_lipschitzOn`); `deriv γ` is measurable (`stronglyMeasurable_deriv`). Jensen
`h_W(∫ g) ≤ ∫ h_W(g)` holds for integrable `g` (`wcl_supp_integral_le`), and the area error is at
most `2ηK` with `η` the modulus of continuity of `γ` at mesh `1/n`.

Catalogue: SF-09 (unnumbered `wulff_curve_energy_sq_lipschitz`, `wulff_curve_energy_sq_piecewise_C1`; helpers unnumbered).
-/

set_option autoImplicit false

open Real NNReal

namespace Coelestis.Surface

open Set MeasureTheory Pointwise

/-- Interval integrability from an a.e. bound on `(a, b]`. -/
theorem wcl_ii_of_bound {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable φ (volume.restrict (Ioc a b)))
    (hb : ∀ᵐ t, t ∈ Ioc a b → ‖φ t‖ ≤ C) : IntervalIntegrable φ volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const ?_ ?_
  · rw [uIoc_of_le hab]; exact hm
  · rw [uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hb

theorem wcl_cross_ii (p : ℝ × ℝ) {g : ℝ → ℝ × ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s => wulffPolyCross p (g s)) volume a b := by
  have h : IntervalIntegrable (fun s => wcvCrossL p (g s)) volume a b :=
    ⟨(wcvCrossL p).integrable_comp hg.1, (wcvCrossL p).integrable_comp hg.2⟩
  simpa only [wcv_crossL_apply] using h

/-- Jensen-type inequality `h_W(∫ g) ≤ ∫ h_W(g)` for integrable `g`. -/
theorem wcl_supp_integral_le {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R)
    (h0 : (0 : ℝ × ℝ) ∈ W) {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ × ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hsg : IntervalIntegrable (fun t => wulffSetSupportVec W (g t)) volume a b) :
    wulffSetSupportVec W (∫ t in a..b, g t) ≤ ∫ t in a..b, wulffSetSupportVec W (g t) := by
  apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
  rintro _ ⟨p, hp, rfl⟩
  show wulffPolyCross p (∫ t in a..b, g t) ≤ _
  rw [wcv_cross_integral p hg]
  exact intervalIntegral.integral_mono_on hab (wcl_cross_ii p hg) hsg fun t _ =>
    wcv_le_supp hR (g t) hp

theorem wcl_supp_abs_le {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R)
    (h0 : (0 : ℝ × ℝ) ∈ W) (u : ℝ × ℝ) : |wulffSetSupportVec W u| ≤ 2 * R * ‖u‖ := by
  have hlo : 0 ≤ wulffSetSupportVec W u := by
    have := wcv_le_supp hR u h0
    simpa [wulffPolyCross] using this
  have hz : wulffSetSupportVec W 0 ≤ 0 := by
    apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
    rintro _ ⟨p, _, rfl⟩
    simp [wulffPolyCross]
  have := wcv_supp_le_add hR h0 u 0
  rw [sub_zero] at this
  rw [abs_of_nonneg hlo]
  linarith

/-- Almost-everywhere core: the curve inequality for `γ` continuous on `[0,1]` and any `g` with
`γ b − γ a = ∫ₐᵇ g` on `[0,1]`, `g` a.e.-strongly measurable and `‖g‖ ≤ M` a.e. on `(0,1]`, from
the polygonal inequality `h23` (SF-09.12). -/
theorem wcl_core (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (h0 : (0 : ℝ × ℝ) ∈ W)
    (h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2)
    (γ g : ℝ → ℝ × ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hcont : ContinuousOn γ (Icc 0 1))
    (hgm : AEStronglyMeasurable g volume) (hgM : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → ‖g t‖ ≤ M)
    (hftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → γ b - γ a = ∫ s in a..b, g s)
    (hclosed : γ 0 = γ 1) :
    (∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (g t)) * (2 * (volume W).toReal) ≤
      (∫ t in (0 : ℝ)..1, wulffSetSupportVec W (g t)) ^ 2 := by
  obtain ⟨R, hR⟩ := hW.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 h0)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set V := (volume W).toReal with hVdef
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set A := ∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (g t) with hAdef
  set E := ∫ t in (0 : ℝ)..1, wulffSetSupportVec W (g t) with hEdef
  have hgi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g volume a b :=
    fun a b ha hab hb => wcl_ii_of_bound hab hgm.restrict (by
      filter_upwards [hgM] with t ht hts using ht ⟨ha.trans_lt hts.1, hts.2.trans hb⟩)
  have hsi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s => wulffSetSupportVec W (g s)) volume a b :=
    fun a b ha hab hb => wcl_ii_of_bound (C := 2 * R * M) hab
      ((wcv_supp_continuous hR h0).comp_aestronglyMeasurable hgm).restrict (by
        filter_upwards [hgM] with t ht hts
        rw [Real.norm_eq_abs]
        refine (wcl_supp_abs_le hR h0 _).trans ?_
        have := ht ⟨ha.trans_lt hts.1, hts.2.trans hb⟩
        have := norm_nonneg (g t)
        nlinarith)
  have hci : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s => wulffPolyCross (γ s) (g s)) volume a b := by
    intro a b ha hab hb
    have hsub : Ioc a b ⊆ Icc 0 1 := fun s hs => ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    have hγm : AEStronglyMeasurable γ (volume.restrict (Ioc a b)) :=
      (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hgm' : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := hgm.restrict
    refine wcl_ii_of_bound (C := 2 * B * M) hab ?_ ?_
    · show AEStronglyMeasurable (fun s => (γ s).1 * (g s).2 - (γ s).2 * (g s).1) _
      exact (hγm.fst.mul hgm'.snd).sub (hγm.snd.mul hgm'.fst)
    · filter_upwards [hgM] with t ht hts
      rw [Real.norm_eq_abs]
      refine (wcv_cross_abs_le _ _).trans ?_
      have h1 := hB t (hsub hts)
      have h2 := ht ⟨ha.trans_lt hts.1, hts.2.trans hb⟩
      have := norm_nonneg (γ t)
      have := norm_nonneg (g t)
      nlinarith
  have hunif := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
  have key : ∀ η > 0, A * (2 * V) ≤ E ^ 2 + η * (4 * M * V) := by
    intro η hη
    obtain ⟨δ, hδ, hδγ⟩ := hunif η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hinv : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hn; linarith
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
      hftc (t k) (t (k + 1)) (ht0k k) (hmono k) (ht1 k hk)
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
    have hEn : ∑ k ∈ Finset.range n, wulffSetSupportVec W (f (k + 1) - f k) ≤ E := by
      have hint : ∀ k < n, IntervalIntegrable (fun s => wulffSetSupportVec W (g s)) volume
          (t k) (t (k + 1)) := fun k hk => hsi _ _ (ht0k k) (hmono k) (ht1 k hk)
      have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
      rw [ht0, htn] at hsum
      rw [hEdef, ← hsum]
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
    have hpoly' : (∑ k ∈ Finset.range n, wulffPolyCross (f k) (f (k + 1))) * (2 * V) ≤ E ^ 2 := by
      rw [← hS]
      refine hpoly.trans ?_
      rw [hen]
      exact pow_le_pow_left₀ hEn0 hEn 2
    have hAint : ∀ k < n, IntervalIntegrable (fun s => wulffPolyCross (γ s) (g s)) volume
        (t k) (t (k + 1)) := fun k hk => hci _ _ (ht0k k) (hmono k) (ht1 k hk)
    have hAsum := intervalIntegral.sum_integral_adjacent_intervals hAint
    rw [ht0, htn] at hAsum
    have hpiece : ∀ k < n, |wulffPolyCross (f k) (f (k + 1)) -
        ∫ s in t k..t (k + 1), wulffPolyCross (γ s) (g s)| ≤ 2 * η * M * (1 / n) := by
      intro k hk
      have hgk := hgi _ _ (ht0k k) (hmono k) (ht1 k hk)
      have h1 : wulffPolyCross (f k) (f (k + 1)) =
          ∫ s in t k..t (k + 1), wulffPolyCross (f k) (g s) := by
        rw [← wcv_cross_integral _ hgk, ← hftc' k hk]
        simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
      have hlen : |t (k + 1) - t k| = 1 / n := by
        rw [hstep k]; exact abs_of_pos (by positivity)
      rw [h1, ← intervalIntegral.integral_sub (wcl_cross_ii _ hgk) (hAint k hk),
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 2 * η * M) ?_).trans
        (le_of_eq (by rw [hlen]))
      filter_upwards [hgM] with s hgs hs
      rw [uIoc_of_le (hmono k)] at hs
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
      have := hgs ⟨(ht0k k).trans_lt hs.1, hs.2.trans (ht1 k hk)⟩
      have := norm_nonneg (f k - γ s)
      have := norm_nonneg (g s)
      nlinarith
    have hclose : |(∑ k ∈ Finset.range n, wulffPolyCross (f k) (f (k + 1))) - A| ≤ 2 * η * M := by
      rw [hAdef, ← hAsum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      rfl
    have := (abs_le.1 hclose).1
    nlinarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hK : 0 ≤ 4 * M * V := by positivity
  have := key (ε / (4 * M * V + 1)) (by positivity)
  have hle : ε / (4 * M * V + 1) * (4 * M * V) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem wcl_ae_ne_one : ∀ᵐ t : ℝ, t ≠ 1 := Measure.ae_ne volume 1

/-- Rademacher on `(0,1]`: a curve Lipschitz on `[0,1]` is differentiable at a.e. `t ∈ (0,1]`. -/
theorem wcl_ae_diff {γ : ℝ → ℝ × ℝ} {K : ℝ≥0} (hlip : LipschitzOnWith K γ (Icc 0 1)) :
    ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
  filter_upwards [hlip.ae_differentiableWithinAt_of_mem_real, wcl_ae_ne_one] with t ht h1 hts
  exact (ht (Ioc_subset_Icc_self hts)).differentiableAt
    (Icc_mem_nhds hts.1 (lt_of_le_of_ne hts.2 h1))

/-- `‖deriv γ‖ ≤ K` at a.e. point of `(0,1]` (in fact at every point of `(0,1)`). -/
theorem wcl_deriv_bound {γ : ℝ → ℝ × ℝ} {K : ℝ≥0} (hlip : LipschitzOnWith K γ (Icc 0 1)) :
    ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → ‖deriv γ t‖ ≤ K := by
  filter_upwards [wcl_ae_ne_one] with t h1 hts
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hts.1 (lt_of_le_of_ne hts.2 h1)) hlip

/-- FTC for a curve Lipschitz on `[0,1]`: `γ b − γ a = ∫ₐᵇ deriv γ` for `0 ≤ a ≤ b ≤ 1`. -/
theorem wcl_ftc {γ : ℝ → ℝ × ℝ} {K : ℝ≥0} (hlip : LipschitzOnWith K γ (Icc 0 1)) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : γ b - γ a = ∫ s in a..b, deriv γ s := by
  have hsub : uIcc a b ⊆ Icc 0 1 := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  have hint : IntervalIntegrable (deriv γ) volume a b :=
    wcl_ii_of_bound (C := K) hab (stronglyMeasurable_deriv γ).aestronglyMeasurable.restrict (by
      filter_upwards [wcl_deriv_bound hlip] with t ht hts
      exact ht ⟨ha.trans_lt hts.1, hts.2.trans hb⟩)
  have comp : ∀ L : (ℝ × ℝ) →L[ℝ] ℝ, L (γ b) - L (γ a) = L (∫ s in a..b, deriv γ s) := by
    intro L
    have hac : AbsolutelyContinuousOnInterval (fun t => L (γ t)) a b :=
      (L.lipschitzWith.comp_lipschitzOnWith (hlip.mono hsub)).absolutelyContinuousOnInterval
    rw [← hac.integral_deriv_eq_sub, ← L.intervalIntegral_comp_comm hint]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [wcl_ae_diff hlip] with t ht hts
    rw [uIoc_of_le hab] at hts
    exact (L.hasFDerivAt.comp_hasDerivAt t
      (ht ⟨ha.trans_lt hts.1, hts.2.trans hb⟩).hasDerivAt).deriv
  have h1 := comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 := comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1 h2
  exact Prod.ext (by rw [Prod.fst_sub]; exact h1) (by rw [Prod.snd_sub]; exact h2)

/-- **Wulff inequality for closed Lipschitz curves (SF-09, unnumbered `wulff_curve_energy_sq_lipschitz`).** For bounded `W`
with `0 ∈ interior W` and `γ : ℝ → ℝ²` Lipschitz on `[0,1]` with `γ 0 = γ 1`:
`(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 · |W| · A(γ)` with `|W|` the Lebesgue measure,
`E_W(γ) = ∫₀¹ h_W(γ')` and `2A(γ) = ∫₀¹ γ × γ'` with the a.e. derivative `γ' = deriv γ`. -/
theorem wulff_curve_energy_sq_lipschitz (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ) (K : ℝ≥0)
    (hlip : LipschitzOnWith K γ (Icc 0 1)) (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 :=
  wcl_core W hW (interior_subset h0)
    (fun v L hL hc => wulff_body_volume_energy_sq W hW h0 v L hL hc) γ (deriv γ) K K.2
    hlip.continuousOn (stronglyMeasurable_deriv γ).aestronglyMeasurable (wcl_deriv_bound hlip)
    (wcl_ftc hlip) hclosed

/-- A C¹ curve on `[a,b]` (continuous on `[a,b]`, derivative on `(a,b)` extending continuously to
`[a,b]`) is Lipschitz on `[a,b]`. -/
theorem wcl_lipschitzOn_of_C1 {a b : ℝ} (γ γ' : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist (γ x) (γ y) ≤ M₀.toNNReal * dist x y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hcont.mono hsub)
      (fun s hs => hderiv s ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩)
      ((hγ'.mono hsub).intervalIntegrable_of_Icc hxy)
    rw [dist_comm, dist_eq_norm, ← hftc, Real.dist_eq, abs_sub_comm, Real.coe_toNNReal']
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_).trans le_rfl
    rw [uIoc_of_le hxy] at hs
    exact (hM₀ s (hsub ⟨hs.1.le, hs.2⟩)).trans (le_max_left _ _)
  refine ⟨M₀.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rcases le_total x y with hxy | hxy
  · exact hle x hx y hy hxy
  · rw [dist_comm, dist_comm x]; exact hle y hy x hx hxy

/-- Round 13's SF-09.15 recovered as a corollary of the Lipschitz version. -/
theorem wulff_curve_energy_sq_of_C1 (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ γ' : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  obtain ⟨K, hK⟩ := wcl_lipschitzOn_of_C1 γ γ' hcont hderiv hγ'
  exact wulff_curve_energy_sq_lipschitz W hW h0 γ K hK hclosed

/-- Gluing: Lipschitz on `[a,b]` and on `[b,c]` with the same constant gives Lipschitz on `[a,c]`. -/
theorem wcl_lip_glue {γ : ℝ → ℝ × ℝ} {K : ℝ≥0} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : LipschitzOnWith K γ (Icc a b)) (h2 : LipschitzOnWith K γ (Icc b c)) :
    LipschitzOnWith K γ (Icc a c) := by
  have cross : ∀ x ∈ Icc a b, ∀ y ∈ Icc b c, dist (γ x) (γ y) ≤ K * dist x y := by
    intro x hx y hy
    have e1 := h1.dist_le_mul x hx b ⟨hab, le_rfl⟩
    have e2 := h2.dist_le_mul b ⟨le_rfl, hbc⟩ y hy
    have hxy : dist x y = dist x b + dist b y := by
      simp only [Real.dist_eq]
      rw [abs_of_nonpos (by linarith [hx.2, hy.1]), abs_of_nonpos (by linarith [hx.2]),
        abs_of_nonpos (by linarith [hy.1])]
      ring
    calc dist (γ x) (γ y) ≤ dist (γ x) (γ b) + dist (γ b) (γ y) := dist_triangle _ _ _
      _ ≤ K * dist x b + K * dist b y := add_le_add e1 e2
      _ = K * dist x y := by rw [hxy]; ring
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x b with hxb | hxb <;> rcases le_total y b with hyb | hyb
  · exact h1.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
  · exact cross x ⟨hx.1, hxb⟩ y ⟨hyb, hy.2⟩
  · rw [dist_comm, dist_comm x]; exact cross y ⟨hy.1, hyb⟩ x ⟨hxb, hx.2⟩
  · exact h2.dist_le_mul x ⟨hxb, hx.2⟩ y ⟨hyb, hy.2⟩

/-- **Wulff inequality for closed piecewise C¹ curves** (corollary of the Lipschitz version). Breakpoints
`0 = s₀ ≤ s₁ ≤ ⋯ ≤ sₘ = 1`; on each piece `[sᵢ, sᵢ₊₁]` the curve is continuous, has derivative
`γ'ᵢ` on `(sᵢ, sᵢ₊₁)`, and `γ'ᵢ` extends continuously to `[sᵢ, sᵢ₊₁]` (one-sided derivatives may
differ at the breakpoints). Energy and area use the a.e. derivative `deriv γ`. -/
theorem wulff_curve_energy_sq_piecewise_C1 (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ) (γ' : ℕ → ℝ → ℝ × ℝ) (m : ℕ) (s : ℕ → ℝ)
    (hs0 : s 0 = 0) (hsm : s m = 1) (hsmono : ∀ i < m, s i ≤ s (i + 1))
    (hcont : ∀ i < m, ContinuousOn γ (Icc (s i) (s (i + 1))))
    (hderiv : ∀ i < m, ∀ t ∈ Ioo (s i) (s (i + 1)), HasDerivAt γ (γ' i t) t)
    (hγ' : ∀ i < m, ContinuousOn (γ' i) (Icc (s i) (s (i + 1))))
    (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  have hchain : ∀ j ≤ m, s 0 ≤ s j ∧ ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (s 0) (s j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨le_rfl, 0, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      rw [Icc_self, mem_singleton_iff] at hx hy
      rw [hx, hy]; simp
    | succ j ih =>
      intro hj
      obtain ⟨hle, K₁, hK₁⟩ := ih (by omega)
      obtain ⟨K₂, hK₂⟩ := wcl_lipschitzOn_of_C1 γ (γ' j) (hcont j hj) (hderiv j hj) (hγ' j hj)
      exact ⟨hle.trans (hsmono j hj), max K₁ K₂, wcl_lip_glue hle (hsmono j hj)
        (hK₁.weaken (le_max_left _ _)) (hK₂.weaken (le_max_right _ _))⟩
  obtain ⟨_, K, hK⟩ := hchain m le_rfl
  rw [hs0, hsm] at hK
  exact wulff_curve_energy_sq_lipschitz W hW h0 γ K hK hclosed

end Coelestis.Surface
