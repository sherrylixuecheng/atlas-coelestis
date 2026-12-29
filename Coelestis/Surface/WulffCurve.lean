import Coelestis.Surface.WulffHullTranslate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Basic.Real.Pointwise

/-!
# SF-09 · Wulff inequality for closed C¹ curves

**Theory.** Planar Wulff inequality with a general Wulff shape `W` against curved competitors. Let
`W ⊆ ℝ²` be bounded with `0 ∈ interior W`, with support function `h_W(u) = sup_{p ∈ W} p × u`
evaluated at a vector `u` (`wulffSetSupportVec`; for `u = ℓ (cos ψ, sin ψ)`, `ℓ ≥ 0`, this is
`ℓ · h_W(n(ψ))` with the outward normal `n(ψ) = (sin ψ, −cos ψ)` of round 6,
`wulffSetSupportVec_smul_dir`). A competitor is a closed curve `γ : [0,1] → ℝ²`. Its energy is
`E_W(γ) = ∫₀¹ h_W(γ'(t)) dt = ∫₀¹ h_W(n(t)) |γ'(t)| dt` (`wulffCurveEnergy`) and twice its signed area
is `2A(γ) = ∫₀¹ (x y' − y x') dt` (`wulffCurveArea2`), both with `deriv γ`.

**Result.** `wulff_curve_energy_sq`: `(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 |W| A(γ)`, `|W|`
the Lebesgue measure of `W`.

**Assumptions.** `W` bounded, `0 ∈ interior W` (compactness, convexity, measurability not used).
`γ` continuous on `[0,1]`, `HasDerivAt γ (γ' t) t` for `t ∈ (0,1)`, `γ'` continuous on `[0,1]`
(C¹ up to the endpoints), `γ 0 = γ 1`. No simplicity, orientation or regularity of the trace is
assumed (signed area); `γ'` may vanish.

**Not covered.** Equality case for curves; rectifiable or Lipschitz (non-C¹) curves; dimension three.

**Proof sketch.** Inscribed polygon with vertices `γ(k/n)`. Edge `k` is `∫_{t_k}^{t_{k+1}} γ'` (FTC),
and `h_W(∫ g) ≤ ∫ h_W(g)` because `p × ∫ g = ∫ p × g ≤ ∫ h_W(g)` for each `p ∈ W`
(`wcv_supp_integral_le`), so the polygon's energy is at most `E_W(γ)` and nonnegative (`0 ∈ W`).
SF-09.12 (`wulff_body_volume_energy_sq`) for the polygon gives `S_n · 2|W| ≤ E_W(γ)²`. The shoelace
sum `S_n = ∑ γ(t_k) × γ(t_{k+1}) = ∑ ∫ γ(t_k) × γ'` differs from `∫ γ × γ'` by at most `2ηM`
(`η` the modulus of uniform continuity of `γ` at mesh `1/n`, `M = max |γ'|`); let `η → 0`.

Catalogue: SF-09 (proposed SF-09.15; helpers unnumbered).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Pointwise

/-- Support function of `S` evaluated at a vector: `h_S(u) = sup_{p ∈ S} p × u`. For
`u = ℓ (cos ψ, sin ψ)` with `ℓ ≥ 0` it is `ℓ · h_S(n(ψ))` (`wulffSetSupportVec_smul_dir`). -/
noncomputable def wulffSetSupportVec (S : Set (ℝ × ℝ)) (u : ℝ × ℝ) : ℝ :=
  sSup ((fun p => wulffPolyCross p u) '' S)

/-- Anisotropic energy `∫₀¹ h_S(γ'(t)) dt = ∫₀¹ h_S(n(t)) |γ'(t)| dt` of a parametrized curve. -/
noncomputable def wulffCurveEnergy (S : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, wulffSetSupportVec S (deriv γ t)

/-- Twice the signed area of a parametrized curve: `∫₀¹ (x y' − y x') dt`. -/
noncomputable def wulffCurveArea2 (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (deriv γ t)

/-- `h_S(ℓ d(ψ)) = ℓ h_S(n(ψ))` for `ℓ ≥ 0`: the curve energy density is `h_S(n)·|γ'|`. -/
theorem wulffSetSupportVec_smul_dir (S : Set (ℝ × ℝ)) (ℓ ψ : ℝ) (hℓ : 0 ≤ ℓ) :
    wulffSetSupportVec S (ℓ • wulffPolyDir ψ) = ℓ * wulffSetSupport S ψ := by
  unfold wulffSetSupportVec wulffSetSupport
  have hset : (fun p => wulffPolyCross p (ℓ • wulffPolyDir ψ)) '' S =
      ℓ • ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' S) := by
    rw [← Set.image_smul, Set.image_image]
    congr 1
    funext p
    simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hset, Real.sSup_smul_of_nonneg hℓ, smul_eq_mul]

theorem wcv_cross_abs_le (p u : ℝ × ℝ) : |wulffPolyCross p u| ≤ 2 * ‖p‖ * ‖u‖ := by
  have h1 := norm_fst_le p
  have h2 := norm_snd_le p
  have h3 := norm_fst_le u
  have h4 := norm_snd_le u
  rw [Real.norm_eq_abs] at h1 h2 h3 h4
  unfold wulffPolyCross
  calc |p.1 * u.2 - p.2 * u.1| ≤ |p.1 * u.2| + |p.2 * u.1| := abs_sub _ _
    _ = |p.1| * |u.2| + |p.2| * |u.1| := by rw [abs_mul, abs_mul]
    _ ≤ ‖p‖ * ‖u‖ + ‖p‖ * ‖u‖ :=
        add_le_add (mul_le_mul h1 h4 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖p‖ * ‖u‖ := by ring

theorem wcv_bdd {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R) (u : ℝ × ℝ) :
    BddAbove ((fun p => wulffPolyCross p u) '' W) := by
  refine ⟨2 * R * ‖u‖, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h := wcv_cross_abs_le p u
  have := hR p hp
  have : 2 * ‖p‖ * ‖u‖ ≤ 2 * R * ‖u‖ := by
    have := norm_nonneg u
    nlinarith
  exact (le_abs_self _).trans (h.trans this)

theorem wcv_le_supp {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R) (u : ℝ × ℝ)
    {p : ℝ × ℝ} (hp : p ∈ W) : wulffPolyCross p u ≤ wulffSetSupportVec W u :=
  le_csSup (wcv_bdd hR u) ⟨p, hp, rfl⟩

theorem wcv_supp_le_add {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R)
    (h0 : (0 : ℝ × ℝ) ∈ W) (u v : ℝ × ℝ) :
    wulffSetSupportVec W u ≤ wulffSetSupportVec W v + 2 * R * ‖u - v‖ := by
  apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
  rintro _ ⟨p, hp, rfl⟩
  have hsplit : wulffPolyCross p u = wulffPolyCross p v + wulffPolyCross p (u - v) := by
    simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
  have h1 := wcv_le_supp hR v hp
  have h2 := wcv_cross_abs_le p (u - v)
  have h3 := hR p hp
  have h4 : 2 * ‖p‖ * ‖u - v‖ ≤ 2 * R * ‖u - v‖ := by
    have := norm_nonneg (u - v)
    nlinarith
  show wulffPolyCross p u ≤ _
  rw [hsplit]
  linarith [le_abs_self (wulffPolyCross p (u - v))]

theorem wcv_supp_continuous {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R)
    (h0 : (0 : ℝ × ℝ) ∈ W) : Continuous (wulffSetSupportVec W) :=
  (LipschitzWith.of_le_add_mul' (2 * R) fun u v => by
    rw [dist_eq_norm]; exact wcv_supp_le_add hR h0 u v).continuous

theorem wcv_cross_contOn {g k : ℝ → ℝ × ℝ} {s : Set ℝ} (hg : ContinuousOn g s)
    (hk : ContinuousOn k s) : ContinuousOn (fun t => wulffPolyCross (g t) (k t)) s := by
  unfold wulffPolyCross
  exact ((continuous_fst.comp_continuousOn hg).mul (continuous_snd.comp_continuousOn hk)).sub
    ((continuous_snd.comp_continuousOn hg).mul (continuous_fst.comp_continuousOn hk))

/-- `p × ·` as a continuous linear map. -/
noncomputable def wcvCrossL (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem wcv_crossL_apply (p u : ℝ × ℝ) : wcvCrossL p u = wulffPolyCross p u := by
  simp [wcvCrossL, wulffPolyCross]

theorem wcv_cross_integral (p : ℝ × ℝ) {g : ℝ → ℝ × ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    wulffPolyCross p (∫ t in a..b, g t) = ∫ t in a..b, wulffPolyCross p (g t) := by
  have := (wcvCrossL p).intervalIntegral_comp_comm hg
  simp only [wcv_crossL_apply] at this
  exact this.symm

/-- Jensen-type inequality for the support function: `h_W(∫ g) ≤ ∫ h_W(g)`. -/
theorem wcv_supp_integral_le {W : Set (ℝ × ℝ)} {R : ℝ} (hR : ∀ p ∈ W, ‖p‖ ≤ R)
    (h0 : (0 : ℝ × ℝ) ∈ W) {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ × ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    wulffSetSupportVec W (∫ t in a..b, g t) ≤ ∫ t in a..b, wulffSetSupportVec W (g t) := by
  apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
  rintro _ ⟨p, hp, rfl⟩
  show wulffPolyCross p (∫ t in a..b, g t) ≤ _
  rw [wcv_cross_integral p (hg.intervalIntegrable_of_Icc hab)]
  apply intervalIntegral.integral_mono_on hab
  · exact (wcv_cross_contOn continuousOn_const hg).intervalIntegrable_of_Icc hab
  · exact ((wcv_supp_continuous hR h0).comp_continuousOn hg).intervalIntegrable_of_Icc hab
  · intro t _
    exact wcv_le_supp hR (g t) hp

/-- Walk entry `(arg u, |u|)` of a vector `u`. -/
noncomputable def wcvEntry (u : ℝ × ℝ) : ℝ × ℝ :=
  (Complex.arg (⟨u.1, u.2⟩ : ℂ), ‖(⟨u.1, u.2⟩ : ℂ)‖)

theorem wcv_entry_vec (u : ℝ × ℝ) : wulffWalkVec (wcvEntry u) = u := by
  simp only [wulffWalkVec, wcvEntry, wulffPolyDir, Prod.smul_mk, smul_eq_mul,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

theorem wcv_entry_energy (W : Set (ℝ × ℝ)) (u : ℝ × ℝ) :
    (wcvEntry u).2 * wulffSetSupport W (wcvEntry u).1 = wulffSetSupportVec W u := by
  rw [← wulffSetSupportVec_smul_dir W (wcvEntry u).2 (wcvEntry u).1
    (norm_nonneg _ : (0 : ℝ) ≤ ‖(⟨u.1, u.2⟩ : ℂ)‖)]
  have h := wcv_entry_vec u
  unfold wulffWalkVec at h
  rw [h]

theorem wcv_list_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m n : ℕ) :
    ((List.range' m n).map g).sum = ∑ k ∈ Finset.range n, g (m + k) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [show m + 1 + k = m + (k + 1) by omega]

theorem wcv_shoelace (f : ℕ → ℝ × ℝ) (m n : ℕ) :
    wulffPolyShoelace (f m) ((List.range' m n).map fun k => f (k + 1) - f k) =
      ∑ k ∈ Finset.range n, wulffPolyCross (f (m + k)) (f (m + k + 1)) := by
  induction n generalizing m with
  | zero => simp [wulffPolyShoelace]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, wulffPolyShoelace,
      show f m + (f (m + 1) - f m) = f (m + 1) by abel, ih (m + 1), Finset.sum_range_succ',
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      rw [show m + 1 + k = m + (k + 1) by omega]

/-- Core of the curve Wulff inequality, from the polygonal inequality `h23` (SF-09.12). -/
theorem wcv_core (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W) (h0 : (0 : ℝ × ℝ) ∈ W)
    (h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2)
    (γ γ' : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hclosed : γ 0 = γ 1) :
    (∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (γ' t)) * (2 * (volume W).toReal) ≤
      (∫ t in (0 : ℝ)..1, wulffSetSupportVec W (γ' t)) ^ 2 := by
  obtain ⟨R, hR⟩ := hW.exists_norm_le
  set V := (volume W).toReal with hVdef
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set A := ∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (γ' t) with hAdef
  set E := ∫ t in (0 : ℝ)..1, wulffSetSupportVec W (γ' t) with hEdef
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'
  set M := max M₀ 0
  have hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ' s‖ ≤ M := fun s hs => (hM₀ s hs).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  have hunif := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
  -- for every η > 0, A·2V ≤ E² + η·(4MV)
  have key : ∀ η > 0, A * (2 * V) ≤ E ^ 2 + η * (4 * M * V) := by
    intro η hη
    obtain ⟨δ, hδ, hδγ⟩ := hunif η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hnpos
    have hinv : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hn; linarith
    set t : ℕ → ℝ := fun k => (k : ℝ) / n with htdef
    have ht0 : t 0 = 0 := by simp [t]
    have htn : t n = 1 := div_self hnpos.ne'
    have hstep : ∀ k, t (k + 1) - t k = 1 / n := by
      intro k; simp only [t]; push_cast; ring
    have hmono : ∀ k, t k ≤ t (k + 1) := fun k => by linarith [hstep k, (by positivity : (0:ℝ) ≤ 1 / n)]
    have hsub : ∀ k < n, Icc (t k) (t (k + 1)) ⊆ Icc 0 1 := by
      intro k hk s hs
      have h1 : 0 ≤ t k := by simp only [t]; positivity
      have h2 : t (k + 1) ≤ 1 := by
        simp only [t]; rw [div_le_one hnpos]; exact_mod_cast hk
      exact ⟨h1.trans hs.1, hs.2.trans h2⟩
    set f : ℕ → ℝ × ℝ := fun k => γ (t k) with hfdef
    have hftc : ∀ k < n, f (k + 1) - f k = ∫ s in t k..t (k + 1), γ' s := by
      intro k hk
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hmono k)
        (hcont.mono (hsub k hk)) (fun x hx => hderiv x ?_)
        ((hγ'.mono (hsub k hk)).intervalIntegrable_of_Icc (hmono k))).symm
      have := hsub k hk ⟨hx.1.le, hx.2.le⟩
      have h1 : 0 ≤ t k := (hsub k hk ⟨le_rfl, hmono k⟩).1
      have h2 : t (k + 1) ≤ 1 := (hsub k hk ⟨hmono k, le_rfl⟩).2
      exact ⟨lt_of_le_of_lt h1 hx.1, lt_of_lt_of_le hx.2 h2⟩
    -- the inscribed polygon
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
    -- energy of the polygon ≤ energy of the curve
    have hEn : ∑ k ∈ Finset.range n, wulffSetSupportVec W (f (k + 1) - f k) ≤ E := by
      have hint : ∀ k < n, IntervalIntegrable (fun s => wulffSetSupportVec W (γ' s)) volume
          (t k) (t (k + 1)) := fun k hk =>
        ((wcv_supp_continuous hR h0).comp_continuousOn (hγ'.mono (hsub k hk))).intervalIntegrable_of_Icc
          (hmono k)
      have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
      rw [ht0, htn] at hsum
      rw [hEdef, ← hsum]
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [hftc k hk']
      exact wcv_supp_integral_le hR h0 (hmono k) (hγ'.mono (hsub k hk'))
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
    -- area of the polygon is close to the area of the curve
    have hAint : ∀ k < n, IntervalIntegrable (fun s => wulffPolyCross (γ s) (γ' s)) volume
        (t k) (t (k + 1)) := fun k hk =>
      (wcv_cross_contOn (hcont.mono (hsub k hk)) (hγ'.mono (hsub k hk))).intervalIntegrable_of_Icc
        (hmono k)
    have hAsum := intervalIntegral.sum_integral_adjacent_intervals hAint
    rw [ht0, htn] at hAsum
    have hpiece : ∀ k < n, |wulffPolyCross (f k) (f (k + 1)) -
        ∫ s in t k..t (k + 1), wulffPolyCross (γ s) (γ' s)| ≤ 2 * η * M * (1 / n) := by
      intro k hk
      have hγ'i : IntervalIntegrable γ' volume (t k) (t (k + 1)) := (hγ'.mono (hsub k hk)).intervalIntegrable_of_Icc (hmono k)
      have h1 : wulffPolyCross (f k) (f (k + 1)) =
          ∫ s in t k..t (k + 1), wulffPolyCross (f k) (γ' s) := by
        rw [← wcv_cross_integral _ hγ'i, ← hftc k hk]
        simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [h1, ← intervalIntegral.integral_sub
        ((wcv_cross_contOn continuousOn_const (hγ'.mono (hsub k hk))).intervalIntegrable_of_Icc
          (hmono k)) (hAint k hk), ← Real.norm_eq_abs, ← hstep k]
      rw [← abs_of_nonneg (by linarith [hmono k] : 0 ≤ t (k + 1) - t k)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [Set.uIoc_of_le (hmono k)] at hs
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
      have heq : wulffPolyCross (f k) (γ' s) - wulffPolyCross (γ s) (γ' s) =
          wulffPolyCross (f k - γ s) (γ' s) := by
        simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq, Real.norm_eq_abs]
      refine (wcv_cross_abs_le _ _).trans ?_
      have := hM s hs01
      have := norm_nonneg (f k - γ s)
      have := norm_nonneg (γ' s)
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

/-- Conditional form of the curve inequality: from the polygonal inequality `h23` for `W`
(SF-09.12), `(2A(γ)) · (2|W|) ≤ E_W(γ)²` with the `deriv`-based definitions. -/
theorem wcv_main_of_h23 (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W)
    (h23 : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) → wulffWalkSum L = 0 →
      wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ≤
        wulffWalkSetEnergy W L ^ 2)
    (γ γ' : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  have hA : wulffCurveArea2 γ = ∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (γ' t) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => by
      simp only [(hderiv t ht).deriv]
  have hE : wulffCurveEnergy W γ = ∫ t in (0 : ℝ)..1, wulffSetSupportVec W (γ' t) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => by
      simp only [(hderiv t ht).deriv]
  rw [hA, hE]
  exact wcv_core W hW (interior_subset h0) h23 γ γ' hcont hderiv hγ' hclosed

/-- **Wulff inequality for closed C¹ curves (SF-09, proposed SF-09.15).** For bounded `W` with
`0 ∈ interior W` and a closed curve `γ : [0,1] → ℝ²` (continuous on `[0,1]`, with derivative `γ'` on
`(0,1)` extending continuously to `[0,1]`, `γ 0 = γ 1`):
`(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 · |W| · A(γ)` with `|W|` the Lebesgue measure,
`E_W(γ) = ∫₀¹ h_W(γ')` and `2A(γ) = ∫₀¹ γ × γ'`. -/
theorem wulff_curve_energy_sq (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ γ' : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 :=
  wcv_main_of_h23 W hW h0 (fun v L hL hc => wulff_body_volume_energy_sq W hW h0 v L hL hc)
    γ γ' hcont hderiv hγ' hclosed

end Coelestis.Surface
