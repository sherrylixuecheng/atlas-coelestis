import Coelestis.CondensedMatter.GLPlanarFiniteInterval

/-!
# CD-94 · A non-constant witness for the finite-interval planar GL identity

The tests in `GLPlanarFiniteInterval.lean` use constant profiles, for which
`∫ (f')² = 0` and both sides of CD-94.1 vanish.  This file builds a profile
with `f' ≠ 0` on the whole interval.

Route.  The first-order system `f' = -A f / √2`, `A' = (1 - f²) / √2` has no
elementary non-constant solution, so a local solution through
`(f, A)(0) = (1/3, 2/3)` is taken from Mathlib's Picard–Lindelöf theorem, in a
closed ball of radius at most `1/10` around that point.  Composing with a
`C¹` saturation `σ` (identity on `[-δ, δ]`, bounded) gives functions on all of
`ℝ` with continuous derivatives that solve the system on `[-δ, δ]`.

For `Q = A f²` one has `Q' = f² h / √2` with `h = 1 - f² - 2 A²`, and
`h' = A (6 f² - 4) / √2 < 0` in the ball.  The initial point satisfies
`h = 0`, so `Q` increases on `[-δ, 0]` and decreases on `[0, δ]`; the
intermediate value theorem then gives `l < r` with `Q l = Q r`, the boundary
condition of CD-94.  In the ball `A > 0` and `f > 0`, so `f' < 0` and
`∫_l^r (f')² > 0`.  The checks apply CD-94.1 and CD-94.2 to this profile
and record the strict sign of the energy for `κ = 1` and `κ = 1/2`.
-/

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter.GLPlanarFiniteIntervalODE

open Coelestis.CondensedMatter Metric Set
open scoped NNReal

/-- The first-order planar vector field on `(f, A)`. -/
private noncomputable def bpsField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(p.2 * p.1) / Real.sqrt 2, (1 - p.1 ^ 2) / Real.sqrt 2)

private lemma bpsField_contDiff : ContDiff ℝ 1 bpsField := by
  unfold bpsField
  fun_prop

private lemma hasDerivAt_prod_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s => (γ s).1) v.1 t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h
  exact h1

private lemma hasDerivAt_prod_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s => (γ s).2) v.2 t := by
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h
  exact h1

/-- A global `C¹` profile solving the first-order system on `[-δ, δ]`, through
`(1/3, 2/3)` at `0`, and staying within `1/10` of that point. -/
private lemma exists_local_profile :
    ∃ (δ : ℝ) (f A φ : ℝ → ℝ), 0 < δ ∧ Continuous φ ∧
      (∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2 * φ x) x) ∧
      (∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2 * φ x) x) ∧
      (∀ x ∈ Icc (-δ) δ, φ x = 1) ∧ f 0 = 1 / 3 ∧ A 0 = 2 / 3 ∧
      (∀ x, |f x - 1 / 3| ≤ 1 / 10 ∧ |A x - 2 / 3| ≤ 1 / 10) := by
  obtain ⟨x₀, hx₀⟩ : ∃ p : ℝ × ℝ, p = (1 / 3, 2 / 3) := ⟨_, rfl⟩
  -- Picard–Lindelöf data around `x₀`.
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one
      (bpsField_contDiff.contDiffAt : ContDiffAt ℝ 1 bpsField x₀)
  have hpl0 := hpl 0
  have har : (r : ℝ) ≤ a := by
    have hmax : (L : ℝ) * max ((0 + ε) - 0) (0 - (0 - ε)) ≤ a - r := hpl0.mul_max_le
    have hnn : (0 : ℝ) ≤ (L : ℝ) * max ((0 + ε) - 0) (0 - (0 - ε)) :=
      mul_nonneg (NNReal.coe_nonneg L) (le_max_of_le_left (by linarith))
    linarith
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have ha : 0 < a := NNReal.coe_pos.mp (by linarith)
  let b : ℝ≥0 := ⟨1 / 10, by norm_num⟩
  have hb : (0 : ℝ≥0) < min a b :=
    lt_min ha (NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 10; norm_num))
  obtain ⟨ε', hε', hpl'⟩ :=
    IsPicardLindelof.exists_shrink_radius hε hpl0 (a' := min a b) (r' := 0)
      (min_le_left _ _) hb
  have hx₀mem : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ) :=
    mem_closedBall_self (NNReal.coe_nonneg _)
  obtain ⟨αF, hαF⟩ := ODE.FunSpace.exists_isFixedPt_next hpl' hx₀mem
  have h0mem : (0 : ℝ) ∈ Icc (0 - ε') (0 + ε') :=
    Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hγ0 : αF.compProj 0 = x₀ := by
    have h := ODE.FunSpace.next_apply₀ hpl' hx₀mem αF
    rw [hαF] at h
    rw [ODE.FunSpace.compProj_of_mem h0mem]
    exact h
  have hγd : ∀ t ∈ Icc (0 - ε') (0 + ε'),
      HasDerivWithinAt αF.compProj (bpsField (αF.compProj t)) (Icc (0 - ε') (0 + ε')) t := by
    intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc h0mem hpl'.continuousOn_uncurry
      αF.continuous_compProj.continuousOn
      (fun _ _ ↦ αF.compProj_mem_closedBall hpl'.mul_max_le) x₀ ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hαF]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hball : ∀ t, |(αF.compProj t).1 - 1 / 3| ≤ 1 / 10 ∧
      |(αF.compProj t).2 - 2 / 3| ≤ 1 / 10 := by
    intro t
    have hmem : αF.compProj t ∈ closedBall x₀ ((min a b : ℝ≥0) : ℝ) :=
      αF.compProj_mem_closedBall hpl'.mul_max_le
    have hx1 : x₀.1 = 1 / 3 := congrArg Prod.fst hx₀
    have hx2 : x₀.2 = 2 / 3 := congrArg Prod.snd hx₀
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hx1, hx2] at hmem
    have hab : ((min a b : ℝ≥0) : ℝ) ≤ 1 / 10 := by
      rw [NNReal.coe_min]
      exact min_le_right _ _
    exact ⟨(le_max_left _ _).trans (hmem.trans hab), (le_max_right _ _).trans (hmem.trans hab)⟩
  -- A `C¹` saturation `σ`, equal to the identity on `[-δ, δ]`.
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε' / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  let φ : ℝ → ℝ := fun s => max 0 (min 1 (2 - |s| / δ))
  have hφc : Continuous φ :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const _)))
  have hφ_nn : ∀ s, 0 ≤ φ s := fun s => le_max_left _ _
  have hφ_le : ∀ s, φ s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
  have hφ_zero : ∀ s, 2 * δ ≤ |s| → φ s = 0 := by
    intro s hs
    have h2 : 2 - |s| / δ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hδ]
      exact hs
    show max 0 (min 1 (2 - |s| / δ)) = 0
    rw [min_eq_right (show 2 - |s| / δ ≤ 1 by linarith), max_eq_left h2]
  have hφ_one : ∀ s ∈ Icc (-δ) δ, φ s = 1 := by
    intro s hs
    have h1 : |s| / δ ≤ 1 := (div_le_one hδ).mpr (abs_le.mpr ⟨hs.1, hs.2⟩)
    show max 0 (min 1 (2 - |s| / δ)) = 1
    rw [min_eq_left (show (1 : ℝ) ≤ 2 - |s| / δ by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
  let σ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, φ s
  have hσd : ∀ x, HasDerivAt σ (φ x) x := fun x =>
    (hφc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hσ0 : σ 0 = 0 := by
    show (∫ s in (0 : ℝ)..0, φ s) = 0
    exact intervalIntegral.integral_same
  have hnorm : ∀ s, ‖φ s‖ ≤ 1 := fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn s)]
    exact hφ_le s
  have hsmall : ∀ y, |y| ≤ 2 * δ → |σ y| ≤ 2 * δ := by
    intro y hy
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (f := φ)
      (C := 1) (fun s _ => hnorm s)
    rw [Real.norm_eq_abs, sub_zero, one_mul] at h
    exact h.trans hy
  have hshift : ∀ c y : ℝ, (∀ s ∈ uIcc c y, 2 * δ ≤ |s|) → σ y = σ c := by
    intro c y hcy
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hφc.intervalIntegrable 0 c : IntervalIntegrable φ MeasureTheory.volume 0 c)
      (hφc.intervalIntegrable c y : IntervalIntegrable φ MeasureTheory.volume c y)
    have hzero : ∫ s in c..y, φ s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
        (fun s hs => hφ_zero s (hcy s hs))]
      exact intervalIntegral.integral_zero
    show ∫ s in (0 : ℝ)..y, φ s = ∫ s in (0 : ℝ)..c, φ s
    rw [← hsplit, hzero, add_zero]
  have hσbound : ∀ x, |σ x| ≤ 2 * δ := by
    intro x
    rcases le_total (|x|) (2 * δ) with hx | hx
    · exact hsmall x hx
    · rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx
        have heq : σ x = σ (2 * δ) := hshift (2 * δ) x (by
          intro s hs
          rcases Set.mem_uIcc.mp hs with h | h <;> linarith [le_abs_self s, h.1])
        rw [heq]
        exact hsmall (2 * δ) (le_of_eq (abs_of_pos (show (0 : ℝ) < 2 * δ by linarith)))
      · rw [abs_of_nonpos h0] at hx
        have heq : σ x = σ (-(2 * δ)) := hshift (-(2 * δ)) x (by
          intro s hs
          rcases Set.mem_uIcc.mp hs with h | h <;> linarith [neg_abs_le s, h.1, h.2])
        rw [heq]
        exact hsmall _ (le_of_eq (by
          rw [abs_neg, abs_of_pos (show (0 : ℝ) < 2 * δ by linarith)]))
  have hσid : ∀ x ∈ Icc (-δ) δ, σ x = x := by
    intro x hx
    show ∫ s in (0 : ℝ)..x, φ s = x
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro s hs
      apply hφ_one
      rcases Set.mem_uIcc.mp hs with h | h <;>
        exact Set.mem_Icc.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hγat : ∀ x, HasDerivAt αF.compProj (bpsField (αF.compProj (σ x))) (σ x) := by
    intro x
    have hmem : σ x ∈ Ioo (0 - ε') (0 + ε') := by
      have h := abs_le.mp (hσbound x)
      exact Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    exact (hγd (σ x) (Ioo_subset_Icc_self hmem)).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
  refine ⟨δ, fun x => (αF.compProj (σ x)).1, fun x => (αF.compProj (σ x)).2, φ, hδ, hφc,
    ?_, ?_, hφ_one, ?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_prod_fst (hγat x)).comp x (hσd x)
  · intro x
    exact (hasDerivAt_prod_snd (hγat x)).comp x (hσd x)
  · show (αF.compProj (σ 0)).1 = 1 / 3
    rw [hσ0, hγ0, hx₀]
  · show (αF.compProj (σ 0)).2 = 2 / 3
    rw [hσ0, hγ0, hx₀]
  · intro x
    exact hball (σ x)

/-- Along the profile, `A f²` has a strict local maximum at `0`, so it takes
equal values at the ends of some nondegenerate interval in `[-δ, δ]`. -/
private lemma interval_of_profile (δ : ℝ) (f A φ : ℝ → ℝ) (hδ : 0 < δ)
    (hf : ∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2 * φ x) x)
    (hA : ∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2 * φ x) x)
    (hφ1 : ∀ x ∈ Icc (-δ) δ, φ x = 1) (hf0 : f 0 = 1 / 3) (hA0 : A 0 = 2 / 3)
    (hball : ∀ x, |f x - 1 / 3| ≤ 1 / 10 ∧ |A x - 2 / 3| ≤ 1 / 10) :
    ∃ l r : ℝ, -δ ≤ l ∧ l < r ∧ r ≤ δ ∧ A r * f r ^ 2 = A l * f l ^ 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hApos : ∀ x, 0 < A x := fun x => by linarith [(abs_le.mp (hball x).2).1]
  have hfsq : ∀ x, f x ^ 2 < 2 / 3 := fun x => by
    have h := abs_le.mp (hball x).1
    nlinarith [h.1, h.2]
  -- `Q = A f²` and `h = 1 - f² - 2 A²`.
  have hQ : ∀ x, HasDerivAt (fun y => A y * f y ^ 2)
      ((1 - f x ^ 2) / Real.sqrt 2 * φ x * f x ^ 2 +
        A x * (2 * f x * (-(A x * f x) / Real.sqrt 2 * φ x))) x := fun x =>
    ((hA x).fun_mul ((hf x).fun_pow 2)).congr_deriv (by norm_num)
  have hQc : Continuous (fun y => A y * f y ^ 2) :=
    continuous_iff_continuousAt.2 fun x => (hQ x).continuousAt
  have hH : ∀ x, HasDerivAt (fun y => 1 - f y ^ 2 - 2 * A y ^ 2)
      (-(2 * f x * (-(A x * f x) / Real.sqrt 2 * φ x)) -
        2 * (2 * A x * ((1 - f x ^ 2) / Real.sqrt 2 * φ x))) x := fun x =>
    (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hf x).fun_pow 2)).fun_sub
      (((hA x).fun_pow 2).const_mul 2)).congr_deriv (by norm_num)
  have hHc : Continuous (fun y => 1 - f y ^ 2 - 2 * A y ^ 2) :=
    continuous_iff_continuousAt.2 fun x => (hH x).continuousAt
  have hHanti : AntitoneOn (fun y => 1 - f y ^ 2 - 2 * A y ^ 2) (Icc (-δ) δ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hHc.continuousOn
      (fun x _ => (hH x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hH x).deriv, hφ1 x (Ioo_subset_Icc_self hx)]
    have hA' := hApos x
    have hf' := hfsq x
    have key : -(2 * f x * (-(A x * f x) / Real.sqrt 2 * 1)) -
        2 * (2 * A x * ((1 - f x ^ 2) / Real.sqrt 2 * 1)) =
        A x * (6 * f x ^ 2 - 4) / Real.sqrt 2 := by ring
    rw [key]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hs.le
  have hH0 : 1 - f 0 ^ 2 - 2 * A 0 ^ 2 = 0 := by rw [hf0, hA0]; norm_num
  have hmem0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hHleft : ∀ x ∈ Icc (-δ) 0, 0 ≤ 1 - f x ^ 2 - 2 * A x ^ 2 := by
    intro x hx
    have h : 1 - f 0 ^ 2 - 2 * A 0 ^ 2 ≤ 1 - f x ^ 2 - 2 * A x ^ 2 :=
      hHanti ⟨hx.1, by linarith [hx.2]⟩ hmem0 hx.2
    linarith
  have hHright : ∀ x ∈ Icc 0 δ, 1 - f x ^ 2 - 2 * A x ^ 2 ≤ 0 := by
    intro x hx
    have h : 1 - f x ^ 2 - 2 * A x ^ 2 ≤ 1 - f 0 ^ 2 - 2 * A 0 ^ 2 :=
      hHanti hmem0 ⟨by linarith [hx.1], hx.2⟩ hx.1
    linarith
  have hQkey : ∀ x ∈ Icc (-δ) δ, deriv (fun y => A y * f y ^ 2) x =
      f x ^ 2 * (1 - f x ^ 2 - 2 * A x ^ 2) / Real.sqrt 2 := by
    intro x hx
    rw [(hQ x).deriv, hφ1 x hx]
    ring
  have hQmono : MonotoneOn (fun y => A y * f y ^ 2) (Icc (-δ) 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hQc.continuousOn
      (fun x _ => (hQ x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [hQkey x ⟨hx.1.le, by linarith [hx.2]⟩]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hHleft x ⟨hx.1.le, hx.2.le⟩)) hs.le
  have hQanti : AntitoneOn (fun y => A y * f y ^ 2) (Icc 0 δ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hQc.continuousOn
      (fun x _ => (hQ x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [hQkey x ⟨by linarith [hx.1], hx.2.le⟩]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hHright x ⟨hx.1.le, hx.2.le⟩)) hs.le
  have hQl : A (-δ) * f (-δ) ^ 2 ≤ A 0 * f 0 ^ 2 :=
    hQmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hQr : A δ * f δ ^ 2 ≤ A 0 * f 0 ^ 2 :=
    hQanti ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ.le
  rcases le_total (A (-δ) * f (-δ) ^ 2) (A δ * f δ ^ 2) with h | h
  · obtain ⟨l, hl, hlQ⟩ := intermediate_value_Icc (show -δ ≤ (0 : ℝ) by linarith)
      hQc.continuousOn (Set.mem_Icc.mpr ⟨h, hQr⟩)
    exact ⟨l, δ, hl.1, by linarith [hl.2], le_rfl, hlQ.symm⟩
  · obtain ⟨r, hr, hrQ⟩ := intermediate_value_Icc' hδ.le
      hQc.continuousOn (Set.mem_Icc.mpr ⟨h, hQl⟩)
    exact ⟨-δ, r, le_rfl, by linarith [hr.1], hr.2, hrQ⟩

/-- A non-constant profile satisfying every hypothesis of CD-94.1, with
`∫_l^r (f')² > 0`. -/
private lemma exists_nontrivial_profile :
    ∃ (l r : ℝ) (f df A dA : ℝ → ℝ), l < r ∧
      (∀ x, HasDerivAt f (df x) x) ∧ (∀ x, HasDerivAt A (dA x) x) ∧
      Continuous df ∧ Continuous dA ∧
      A r * f r ^ 2 = A l * f l ^ 2 ∧
      (∀ x ∈ Set.uIcc l r,
        dA x = (1 - f x ^ 2) / Real.sqrt 2 ∧ Real.sqrt 2 * df x + A x * f x = 0) ∧
      0 < ∫ x in l..r, df x ^ 2 := by
  obtain ⟨δ, f, A, φ, hδ, hφc, hf, hA, hφ1, hf0, hA0, hball⟩ := exists_local_profile
  obtain ⟨l, r, hl, hlr, hr, hQ⟩ := interval_of_profile δ f A φ hδ hf hA hφ1 hf0 hA0 hball
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  have hdfc : Continuous fun x => -(A x * f x) / Real.sqrt 2 * φ x := by fun_prop
  have hdAc : Continuous fun x => (1 - f x ^ 2) / Real.sqrt 2 * φ x := by fun_prop
  have hsub : ∀ x, l ≤ x → x ≤ r → φ x = 1 := fun x hlx hxr =>
    hφ1 x ⟨by linarith, by linarith⟩
  refine ⟨l, r, f, fun x => -(A x * f x) / Real.sqrt 2 * φ x, A,
    fun x => (1 - f x ^ 2) / Real.sqrt 2 * φ x, hlr, hf, hA, hdfc, hdAc, hQ, ?_, ?_⟩
  · intro x hx
    have hφx : φ x = 1 := by
      rcases Set.mem_uIcc.mp hx with h | h
      · exact hsub x h.1 h.2
      · exfalso
        linarith [h.1, h.2]
    show (1 - f x ^ 2) / Real.sqrt 2 * φ x = (1 - f x ^ 2) / Real.sqrt 2 ∧
      Real.sqrt 2 * (-(A x * f x) / Real.sqrt 2 * φ x) + A x * f x = 0
    rw [hφx, mul_one, mul_one]
    refine ⟨rfl, ?_⟩
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
    ring
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (hdfc.pow 2).intervalIntegrable l r
    · intro x hx
      show 0 < (-(A x * f x) / Real.sqrt 2 * φ x) ^ 2
      have hfpos : 0 < f x := by linarith [(abs_le.mp (hball x).1).1]
      have hApos : 0 < A x := by linarith [(abs_le.mp (hball x).2).1]
      have hq : 0 < A x * f x / Real.sqrt 2 := div_pos (mul_pos hApos hfpos) hs
      rw [hsub x hx.1.le hx.2.le, mul_one, neg_div, neg_sq]
      exact pow_pos hq 2
    · exact hlr

/-- CD-94.1 on a non-constant profile: the energy identity holds for every `κ`
and the gradient integral it multiplies is strictly positive. -/
example : ∃ (l r : ℝ) (f df A dA : ℝ → ℝ), l < r ∧ 0 < (∫ x in l..r, df x ^ 2) ∧
    ∀ κ : ℝ, (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)) =
      ((κ ^ 2)⁻¹ - 2) * (∫ x in l..r, df x ^ 2) := by
  obtain ⟨l, r, f, df, A, dA, hlr, hF, hA, hdf, hdA, hB, hFirst, hpos⟩ :=
    exists_nontrivial_profile
  exact ⟨l, r, f, df, A, dA, hlr, hpos, fun κ =>
    gl_planar_finite_interval_firstOrder_energy κ l r f df A dA hF hA hdf hdA hB hFirst⟩

/-- Known sign for `κ = 1` (type-II side, `κ⁻² - 2 = -1`): the energy of the
non-constant profile is strictly negative. -/
example : ∃ (l r : ℝ) (f df A dA : ℝ → ℝ), l < r ∧
    (∫ x in l..r, glPlanarDensity 1 (f x) (df x) (A x) (dA x)) < 0 := by
  obtain ⟨l, r, f, df, A, dA, hlr, hF, hA, hdf, hdA, hB, hFirst, hpos⟩ :=
    exists_nontrivial_profile
  refine ⟨l, r, f, df, A, dA, hlr, ?_⟩
  rw [gl_planar_finite_interval_firstOrder_energy 1 l r f df A dA hF hA hdf hdA hB hFirst]
  have hc : ((1 : ℝ) ^ 2)⁻¹ - 2 = -1 := by norm_num
  rw [hc]
  linarith

/-- CD-94.2 on the same profile for `κ = 1/2` (`κ⁻² - 2 = 2 ≥ 0`): the
theorem gives nonnegativity, and the identity shows the energy is in fact
strictly positive. -/
example : ∃ (l r : ℝ) (f df A dA : ℝ → ℝ), l < r ∧
    0 ≤ (∫ x in l..r, glPlanarDensity (1 / 2) (f x) (df x) (A x) (dA x)) ∧
    0 < (∫ x in l..r, glPlanarDensity (1 / 2) (f x) (df x) (A x) (dA x)) := by
  obtain ⟨l, r, f, df, A, dA, hlr, hF, hA, hdf, hdA, hB, hFirst, hpos⟩ :=
    exists_nontrivial_profile
  refine ⟨l, r, f, df, A, dA, hlr,
    gl_planar_finite_interval_energy_nonneg (1 / 2) l r f df A dA hF hA hdf hdA hB hlr.le
      hFirst (by norm_num), ?_⟩
  rw [gl_planar_finite_interval_firstOrder_energy (1 / 2) l r f df A dA hF hA hdf hdA hB hFirst]
  have hc : (((1 : ℝ) / 2) ^ 2)⁻¹ - 2 = 2 := by norm_num
  rw [hc]
  linarith

end CoelestisTest.CondensedMatter.GLPlanarFiniteIntervalODE
