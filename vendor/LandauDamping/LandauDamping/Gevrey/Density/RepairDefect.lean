/-
# `thm:P11-defect-repaired` — the repaired defect is `O(ε)` (P11 item 28), the scalar layer

This file carries the constants of `eq:P11-Cdefflat` and the two scalar facts they rest on:

* `Density.Pi1`, the supremum `Π₁ = sup_{r ≥ 1} r^{σ+b+1}e^{−((λ₁−λ̄)/2)r^{s_*}}`, **with its
  `BddAbove` proved before it is used** — `Real.iSup` returns the junk value `0` on an unbounded
  set, and this is the packet's fourth supremum (`GammaStar`, `Ener_eps`, `Phisharp`, `Π₁`);
* `Density.CdefFlat`, `eq:P11-Cdefflat` itself.

The boundedness is `lem:P11-exp-poly` (the landed
`GevreyScalarInequalities.exp_neg_le_expNegPolyConst_mul_rpow_neg`) at `α = (σ+b+1)/s_*`: it turns
`e^{−y}` into `C y^{−α}`, which cancels the polynomial exactly. Nothing here is
Landau-damping-specific except the parameter names.
-/
import Mathlib
import LandauDamping.Gevrey.Density.RepairKernel
import LandauDamping.Volterra.Resolvent.Scalars
import LandauDamping.Volterra.Resolvent.Reduction

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The scalar core of `Π₁` -/

/-- **`lem:P11-exp-poly` in the form `Π₁` needs it.** For `A, c, p > 0` and `r > 0`,

`r^A e^{−c r^p} ≤ expNegPolyConst(A/p) · c^{−A/p}`,

a bound **free of `r`**. The substitution is the trivial one: `e^{−y} ≤ C y^{−A/p}` at
`y = c r^p` contributes exactly `r^{−A}`, which cancels the `r^A`. -/
theorem rpow_mul_exp_neg_mul_rpow_le {A c p r : ℝ} (hA : 0 < A) (hc : 0 < c) (hp : 0 < p)
    (hr : 0 < r) :
    r ^ A * Real.exp (-(c * r ^ p))
      ≤ GevreyScalarInequalities.expNegPolyConst (A / p) * c ^ (-(A / p)) := by
  have hal : (0 : ℝ) < A / p := div_pos hA hp
  have hy : (0 : ℝ) < c * r ^ p := by positivity
  have hrp : (0 : ℝ) ≤ r ^ p := Real.rpow_nonneg hr.le p
  have hE : (0 : ℝ) < GevreyScalarInequalities.expNegPolyConst (A / p) :=
    GevreyScalarInequalities.expNegPolyConst_pos hal
  have hexp := GevreyScalarInequalities.exp_neg_le_expNegPolyConst_mul_rpow_neg hal hy
  have hfac : (c * r ^ p) ^ (-(A / p)) = c ^ (-(A / p)) * r ^ (-A) := by
    rw [Real.mul_rpow hc.le hrp, ← Real.rpow_mul hr.le]
    congr 1
    field_simp
  have hcancel : r ^ A * r ^ (-A) = 1 := by
    rw [← Real.rpow_add hr]
    simp
  calc r ^ A * Real.exp (-(c * r ^ p))
      ≤ r ^ A * (GevreyScalarInequalities.expNegPolyConst (A / p) * (c * r ^ p) ^ (-(A / p))) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hr.le A)
    _ = GevreyScalarInequalities.expNegPolyConst (A / p) * c ^ (-(A / p))
          * (r ^ A * r ^ (-A)) := by rw [hfac]; ring
    _ = GevreyScalarInequalities.expNegPolyConst (A / p) * c ^ (-(A / p)) := by
        rw [hcancel, mul_one]

/-! ## `Π₁` -/

/-- The profile whose supremum over `[1,∞)` is `Π₁`. -/
noncomputable def Pi1Profile (P : LDParameters d) (r : ℝ) : ℝ :=
  r ^ (P.sigma + P.b + 1) * Real.exp (-((P.lam1 - lam P 0) / 2 * r ^ P.sstar))

theorem sigma_add_b_add_one_pos (P : LDParameters d) : 0 < P.sigma + P.b + 1 := by
  have h1 := sigma_nonneg P
  have h2 := P.hb
  linarith

theorem lam1_sub_lam_zero_pos (P : LDParameters d) : 0 < P.lam1 - lam P 0 := by
  have := lam_zero_lt_lam1 P
  linarith

/-- The explicit `r`-free majorant of the profile. -/
noncomputable def Pi1Bound (P : LDParameters d) : ℝ :=
  GevreyScalarInequalities.expNegPolyConst ((P.sigma + P.b + 1) / P.sstar)
    * ((P.lam1 - lam P 0) / 2) ^ (-((P.sigma + P.b + 1) / P.sstar))

theorem Pi1Profile_le_bound (P : LDParameters d) {r : ℝ} (hr : 0 < r) :
    Pi1Profile P r ≤ Pi1Bound P :=
  rpow_mul_exp_neg_mul_rpow_le (sigma_add_b_add_one_pos P)
    (by have := lam1_sub_lam_zero_pos P; linarith) (sstar_pos P) hr

/-- **`BddAbove` before `⨆`** — the junk-value trap (`risk 4`), discharged here. -/
theorem bddAbove_Pi1Profile (P : LDParameters d) :
    BddAbove (Set.range fun r : Set.Ici (1 : ℝ) => Pi1Profile P (r : ℝ)) := by
  refine ⟨Pi1Bound P, ?_⟩
  rintro y ⟨r, rfl⟩
  exact Pi1Profile_le_bound P (lt_of_lt_of_le zero_lt_one r.2)

/-- **`eq:P11-Cdefflat`'s `Π₁`** — `Π₁ = sup_{r ≥ 1} r^{σ+b+1}e^{−((λ₁−λ̄)/2)r^{s_*}} < ∞`. -/
noncomputable def Pi1 (P : LDParameters d) : ℝ :=
  ⨆ r : Set.Ici (1 : ℝ), Pi1Profile P (r : ℝ)

/-- The only way the `⨆` is ever used. -/
theorem le_Pi1 (P : LDParameters d) {r : ℝ} (hr : 1 ≤ r) : Pi1Profile P r ≤ Pi1 P :=
  le_ciSup (f := fun r : Set.Ici (1 : ℝ) => Pi1Profile P (r : ℝ)) (bddAbove_Pi1Profile P) ⟨r, hr⟩

theorem Pi1_pos (P : LDParameters d) : 0 < Pi1 P := by
  refine lt_of_lt_of_le ?_ (le_Pi1 P (le_refl (1 : ℝ)))
  rw [Pi1Profile, Real.one_rpow, one_mul]
  exact Real.exp_pos _

/-! ## `eq:P11-Cdefflat` -/

/-- The branch-free part of the transported kernel's amplitude:
`C_W'·G₀·2^{σ+b}·Π₁·max{Γ_*^{(1)}(0,λ₁,s_*), 1}`.

The `max{·,1}` is the source's own: the low branch pays `Γ_*^{(1)}` and the high branch pays `1`,
and one constant has to dominate both. -/
noncomputable def Lam0 (P : LDParameters d) (C_W' G0 : ℝ) : ℝ :=
  C_W' * G0 * 2 ^ (P.sigma + P.b) * Pi1 P * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1

/-- **`eq:P11-Cdefflat`.**

`C^♭_def = C_W'·G₀·2^{σ+b}·Π₁·max{Γ_*^{(1)}, 1}·(2/(λ₁−λ̄))^{1/s_*}·Γ(1+1/s_*)`,

**independent of `T`, of `ε ∈ (0,1]` and of `k`** — visible on the expression: none of the three
occurs in it. -/
noncomputable def CdefFlat (P : LDParameters d) (C_W' G0 : ℝ) : ℝ :=
  Lam0 P C_W' G0 * (2 / (P.lam1 - lam P 0)) ^ (1 / P.sstar) * Real.Gamma (1 + 1 / P.sstar)

theorem CdefFlat_def (P : LDParameters d) (C_W' G0 : ℝ) :
    CdefFlat P C_W' G0
      = C_W' * G0 * 2 ^ (P.sigma + P.b) * Pi1 P
          * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1
          * (2 / (P.lam1 - lam P 0)) ^ (1 / P.sstar) * Real.Gamma (1 + 1 / P.sstar) := rfl

theorem GammaStarMoment_nonneg (n j : ℕ) (r mu p : ℝ) : 0 ≤ GammaStarMoment n j r mu p :=
  integral_nonneg fun y => gaussMomentIntegrand_nonneg j r mu p y

theorem Lam0_nonneg (P : LDParameters d) {C_W' G0 : ℝ} (hCW : 0 ≤ C_W') (hG : 0 ≤ G0) :
    0 ≤ Lam0 P C_W' G0 := by
  have h2 : (0 : ℝ) < 2 ^ (P.sigma + P.b) := Real.rpow_pos_of_pos two_pos _
  have hPi : (0 : ℝ) < Pi1 P := Pi1_pos P
  have hmax : (0 : ℝ) ≤ max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1 :=
    le_trans zero_le_one (le_max_right _ _)
  rw [Lam0]
  positivity

/-! ## The two pointwise ingredients of `thm:P11-defect-repaired` -/

/-- **The `Π₁` absorption.** For `x ≥ 0`,

`⟨x⟩^{σ+b+1}e^{−(λ₁−λ̄)⟨x⟩^{s_*}} ≤ Π₁·e^{−((λ₁−λ̄)/2)x^{s_*}}`:

split the exponential in halves, spend one half on the polynomial through `Π₁` (legitimate because
`⟨x⟩ ≥ 1`), and relax `⟨x⟩ ≥ x` in the other. -/
theorem gevrey_poly_absorb (P : LDParameters d) {x : ℝ} (hx : 0 ≤ x) :
    jbr x ^ (P.sigma + P.b + 1) * Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar))
      ≤ Pi1 P * Real.exp (-((P.lam1 - lam P 0) / 2 * x ^ P.sstar)) := by
  have hc : (0 : ℝ) < (P.lam1 - lam P 0) / 2 := by
    have := lam1_sub_lam_zero_pos P; linarith
  have hB : (1 : ℝ) ≤ jbr x := one_le_jbr x
  have hxB : x ≤ jbr x := by
    have h := norm_le_jbr (x : ℝ)
    rwa [Real.norm_eq_abs, abs_of_nonneg hx] at h
  have hpow : x ^ P.sstar ≤ jbr x ^ P.sstar :=
    Real.rpow_le_rpow hx hxB (sstar_pos P).le
  have hsplit : Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar))
      = Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar))
        * Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprof : jbr x ^ (P.sigma + P.b + 1)
        * Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar)) ≤ Pi1 P :=
    le_Pi1 P hB
  have htail : Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar))
      ≤ Real.exp (-((P.lam1 - lam P 0) / 2 * x ^ P.sstar)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hpow, hc]
  have hnn : (0 : ℝ) ≤ jbr x ^ (P.sigma + P.b + 1)
      * Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar)) := by
    have := Real.rpow_nonneg (jbr_pos x).le (P.sigma + P.b + 1)
    positivity
  calc jbr x ^ (P.sigma + P.b + 1) * Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar))
      = (jbr x ^ (P.sigma + P.b + 1)
            * Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar)))
          * Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar)) := by
        rw [hsplit]; ring
    _ ≤ Pi1 P * Real.exp (-((P.lam1 - lam P 0) / 2 * jbr x ^ P.sstar)) :=
        mul_le_mul_of_nonneg_right hprof (Real.exp_pos _).le
    _ ≤ Pi1 P * Real.exp (-((P.lam1 - lam P 0) / 2 * x ^ P.sstar)) :=
        mul_le_mul_of_nonneg_left htail (Pi1_pos P).le

/-- **`eq:P11-ratio-again`.** For `0 ≤ τ ≤ t` and `k ≠ 0`, with `x = |k|(t−τ)`,

`⟨t⟩^b𝒜(t;k,kt) ≤ 2^{σ+b}⟨x⟩^{σ+b}e^{λ̄⟨x⟩^{s_*}}·⟨τ⟩^b𝒜(τ;k,kτ)`.

The two landed P10 ratio lemmas (`jbr_ratio_le`, `streamSymbolA_ratio_le`) multiplied, then
`t−τ ≤ x` (because `|k| ≥ 1`), `1+x ≤ 2⟨x⟩`, and `x^s ≤ ⟨x⟩^s ≤ ⟨x⟩^{s_*}` (the last uses
`s < s_*`). Stated in multiplied form rather than as a ratio, which is what the transported-kernel
step consumes. -/
theorem weight_ratio_le (P : LDParameters d) {k : LatticeVec d} (hk : k ≠ 0) {t tau : ℝ}
    (h0 : 0 ≤ tau) (hle : tau ≤ t) :
    jbr t ^ P.b * streamSymbolA P t k
      ≤ 2 ^ (P.sigma + P.b) * jbr (latticeNorm k * (t - tau)) ^ (P.sigma + P.b)
          * Real.exp (lam P 0 * jbr (latticeNorm k * (t - tau)) ^ P.sstar)
        * (jbr tau ^ P.b * streamSymbolA P tau k) := by
  have hb : (0 : ℝ) ≤ P.b := by have := P.hb; linarith
  have hsig : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hkge : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  set x : ℝ := latticeNorm k * (t - tau) with hxdef
  have hdt : (0 : ℝ) ≤ t - tau := by linarith
  have hx0 : (0 : ℝ) ≤ x := by rw [hxdef]; positivity
  have hdx : t - tau ≤ x := by rw [hxdef]; nlinarith
  have hBx : (1 : ℝ) ≤ jbr x := one_le_jbr x
  have hxB : x ≤ jbr x := by
    have h := norm_le_jbr (x : ℝ)
    rwa [Real.norm_eq_abs, abs_of_nonneg hx0] at h
  have hposτ : (0 : ℝ) < jbr tau ^ P.b * streamSymbolA P tau k :=
    Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P tau k
  have hA1 : jbr t ^ P.b / jbr tau ^ P.b ≤ (1 + (t - tau)) ^ P.b :=
    Volterra.Resolvent.jbr_ratio_le hb h0 hle
  have hA2 : streamSymbolA P t k / streamSymbolA P tau k
      ≤ Real.exp (lam P 0 * x ^ P.s) * (1 + x) ^ P.sigma :=
    Volterra.Resolvent.streamSymbolA_ratio_le P h0 hle k
  have hA1' : (1 + (t - tau)) ^ P.b ≤ (1 + x) ^ P.b :=
    Real.rpow_le_rpow (by linarith) (by linarith) hb
  have hmul : (jbr t ^ P.b * streamSymbolA P t k) / (jbr tau ^ P.b * streamSymbolA P tau k)
      ≤ (1 + x) ^ P.b * (Real.exp (lam P 0 * x ^ P.s) * (1 + x) ^ P.sigma) := by
    rw [← div_mul_div_comm]
    refine mul_le_mul (le_trans hA1 hA1') hA2 ?_ (Real.rpow_nonneg (by linarith) _)
    exact div_nonneg (streamSymbolA_pos P t k).le (streamSymbolA_pos P tau k).le
  have hcombine : (1 + x) ^ P.b * (Real.exp (lam P 0 * x ^ P.s) * (1 + x) ^ P.sigma)
      ≤ 2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b)
          * Real.exp (lam P 0 * jbr x ^ P.sstar) := by
    have hpolyeq : (1 + x) ^ P.b * (1 + x) ^ P.sigma = (1 + x) ^ (P.sigma + P.b) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + x)]
      congr 1
      ring
    have hpoly : (1 + x) ^ (P.sigma + P.b) ≤ 2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b) := by
      have h1 : (1 + x) ≤ 2 * jbr x := by linarith
      calc (1 + x) ^ (P.sigma + P.b) ≤ (2 * jbr x) ^ (P.sigma + P.b) :=
            Real.rpow_le_rpow (by linarith) h1 (by linarith)
        _ = 2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b) :=
            Real.mul_rpow (by norm_num) (jbr_pos x).le
    have hexpo : Real.exp (lam P 0 * x ^ P.s) ≤ Real.exp (lam P 0 * jbr x ^ P.sstar) := by
      refine Real.exp_le_exp.mpr ?_
      have hxs : x ^ P.s ≤ jbr x ^ P.s := Real.rpow_le_rpow hx0 hxB (s_pos P).le
      have hss : jbr x ^ P.s ≤ jbr x ^ P.sstar :=
        Real.rpow_le_rpow_of_exponent_le hBx P.hs.le
      have hlam0 : (0 : ℝ) ≤ lam P 0 := (lam_pos P 0).le
      nlinarith [hxs, hss, hlam0]
    have hnn1 : (0 : ℝ) ≤ (1 + x) ^ P.b * (1 + x) ^ P.sigma := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P.b
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P.sigma
      positivity
    have hnn2 : (0 : ℝ) ≤ 2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b) := by
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (P.sigma + P.b)
      have := Real.rpow_nonneg (jbr_pos x).le (P.sigma + P.b)
      positivity
    calc (1 + x) ^ P.b * (Real.exp (lam P 0 * x ^ P.s) * (1 + x) ^ P.sigma)
        = ((1 + x) ^ P.b * (1 + x) ^ P.sigma) * Real.exp (lam P 0 * x ^ P.s) := by ring
      _ ≤ (2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b)) * Real.exp (lam P 0 * x ^ P.s) := by
          rw [hpolyeq]
          exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ (2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b))
            * Real.exp (lam P 0 * jbr x ^ P.sstar) := mul_le_mul_of_nonneg_left hexpo hnn2
  rw [← div_le_iff₀ hposτ]
  exact le_trans hmul hcombine

/-! ## The transported kernel and its `L¹` mass -/

/-- The stretched exponential is integrable on `(0,∞)` for **every** `p > 0`.

Mathlib's `integrableOn_rpow_mul_exp_neg_mul_rpow` asks for `1 ≤ p`, which `s_* ≤ 1` does not
give, so the two pieces are supplied here: boundedness by `1` on `(0,1]`, and the polynomial
majorant `e^{−y} ≤ C y^{−2/p}` of `lem:P11-exp-poly` on `(1,∞)`, which turns the stretched
exponential into `u^{−2}`. -/
theorem integrableOn_exp_neg_mul_rpow {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => Real.exp (-(b * u ^ p))) (Set.Ioi 0) := by
  have hcont : Continuous fun u : ℝ => Real.exp (-(b * u ^ p)) := by
    refine Real.continuous_exp.comp (Continuous.neg (Continuous.const_mul ?_ b))
    exact continuous_iff_continuousAt.mpr fun x => Real.continuousAt_rpow_const x p (Or.inr hp.le)
  have hnn : ∀ u : ℝ, (0 : ℝ) ≤ Real.exp (-(b * u ^ p)) := fun u => (Real.exp_pos _).le
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u)]
    refine Real.exp_le_one_iff.mpr ?_
    have : (0 : ℝ) ≤ b * u ^ p := by
      have := Real.rpow_nonneg hu.1.le p
      positivity
    linarith
  · have hal : (0 : ℝ) < 2 / p := by positivity
    have hE : (0 : ℝ) < GevreyScalarInequalities.expNegPolyConst (2 / p) :=
      GevreyScalarInequalities.expNegPolyConst_pos hal
    have hmaj : IntegrableOn (fun u : ℝ =>
        GevreyScalarInequalities.expNegPolyConst (2 / p) * b ^ (-(2 / p)) * u ^ (-2 : ℝ))
        (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul _
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    have hup : (0 : ℝ) < u ^ p := Real.rpow_pos_of_pos hu0 p
    have hy : (0 : ℝ) < b * u ^ p := by positivity
    have hexp := GevreyScalarInequalities.exp_neg_le_expNegPolyConst_mul_rpow_neg hal hy
    have hfac : (b * u ^ p) ^ (-(2 / p)) = b ^ (-(2 / p)) * u ^ (-2 : ℝ) := by
      rw [Real.mul_rpow hb.le hup.le, ← Real.rpow_mul hu0.le]
      congr 1
      field_simp
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u)]
    rw [hfac] at hexp
    calc Real.exp (-(b * u ^ p))
        ≤ GevreyScalarInequalities.expNegPolyConst (2 / p)
            * (b ^ (-(2 / p)) * u ^ (-2 : ℝ)) := hexp
      _ = GevreyScalarInequalities.expNegPolyConst (2 / p) * b ^ (-(2 / p))
            * u ^ (-2 : ℝ) := by ring

/-- The majorant of the **transported kernel** `M^♭(t,τ,k)`, a function of the time separation
`u = t−τ` alone — which is what makes the whole step a causal convolution and lets P10's own
`Volterra.volterra_absorption_Lp` do the `L¹ ∗ L² → L²` work.

Its amplitude carries the branch factor: `ε` below the cutoff (where `lem:P11-Kflat-diff`'s bound
already has an `ε`) and `1` above it (where the `ε` is recovered from the support condition
`|k| > 1/ε` at the integration step). -/
noncomputable def defKernelMaj (P : LDParameters d) (C_W' G0 ε : ℝ) (k : LatticeVec d)
    (u : ℝ) : ℝ :=
  (if latticeNorm k ≤ ε⁻¹ then ε else 1) * Lam0 P C_W' G0 * (latticeNorm k)⁻¹
    * Real.exp (-((P.lam1 - lam P 0) / 2 * (latticeNorm k * u) ^ P.sstar))

theorem defKernelMaj_nonneg (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W') (hG : 0 ≤ G0)
    (hε0 : 0 < ε) (k : LatticeVec d) (u : ℝ) : 0 ≤ defKernelMaj P C_W' G0 ε k u := by
  have hbf : (0 : ℝ) ≤ if latticeNorm k ≤ ε⁻¹ then ε else 1 := by
    split
    · exact hε0.le
    · exact zero_le_one
  have hL : (0 : ℝ) ≤ Lam0 P C_W' G0 := Lam0_nonneg P hCW hG
  have hiv : (0 : ℝ) ≤ (latticeNorm k)⁻¹ := inv_nonneg.mpr (latticeNorm_nonneg k)
  rw [defKernelMaj]
  positivity

/-- The branch-free half of the transported-kernel estimate: once the polynomial factor of
`lem:P11-Kflat-diff` has been folded into `⟨x⟩^{σ+b+1}`, the ratio bound and the `Π₁` absorption
finish the job. Isolated so that the two branches supply only their own `hBr`. -/
theorem transported_le_aux (P : LDParameters d) {C_W' G0 : ℝ} (hCW : 0 ≤ C_W') (hG : 0 ≤ G0)
    {x iv bfac Br : ℝ} (hx0 : 0 ≤ x) (hiv : 0 ≤ iv) (hbf : 0 ≤ bfac)
    (hBr : jbr x ^ (P.sigma + P.b) * Br
      ≤ bfac * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
          * jbr x ^ (P.sigma + P.b + 1)) :
    (2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b) * Real.exp (lam P 0 * jbr x ^ P.sstar))
        * (Br * iv * Real.exp (-(P.lam1 * jbr x ^ P.sstar)))
      ≤ bfac * Lam0 P C_W' G0 * iv
          * Real.exp (-((P.lam1 - lam P 0) / 2 * x ^ P.sstar)) := by
  have h2 : (0 : ℝ) < 2 ^ (P.sigma + P.b) := Real.rpow_pos_of_pos two_pos _
  have hEd : Real.exp (lam P 0 * jbr x ^ P.sstar) * Real.exp (-(P.lam1 * jbr x ^ P.sstar))
      = Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have habs := gevrey_poly_absorb P hx0
  have hc0 : (0 : ℝ) ≤ 2 ^ (P.sigma + P.b) * iv := by positivity
  have hEdnn : (0 : ℝ) ≤ Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar)) :=
    (Real.exp_pos _).le
  have hamp : (0 : ℝ) ≤ bfac * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
      * 2 ^ (P.sigma + P.b) * iv := by
    have hmax : (0 : ℝ) ≤ max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1 :=
      le_trans zero_le_one (le_max_right _ _)
    positivity
  calc (2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b) * Real.exp (lam P 0 * jbr x ^ P.sstar))
        * (Br * iv * Real.exp (-(P.lam1 * jbr x ^ P.sstar)))
      = (2 ^ (P.sigma + P.b) * iv)
          * ((jbr x ^ (P.sigma + P.b) * Br)
              * (Real.exp (lam P 0 * jbr x ^ P.sstar)
                  * Real.exp (-(P.lam1 * jbr x ^ P.sstar)))) := by ring
    _ = (2 ^ (P.sigma + P.b) * iv)
          * ((jbr x ^ (P.sigma + P.b) * Br)
              * Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar))) := by rw [hEd]
    _ ≤ (2 ^ (P.sigma + P.b) * iv)
          * ((bfac * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
                * jbr x ^ (P.sigma + P.b + 1))
              * Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBr hEdnn) hc0
    _ = (bfac * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
            * 2 ^ (P.sigma + P.b) * iv)
          * (jbr x ^ (P.sigma + P.b + 1)
              * Real.exp (-((P.lam1 - lam P 0) * jbr x ^ P.sstar))) := by ring
    _ ≤ (bfac * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
            * 2 ^ (P.sigma + P.b) * iv)
          * (Pi1 P * Real.exp (-((P.lam1 - lam P 0) / 2 * x ^ P.sstar))) :=
        mul_le_mul_of_nonneg_left habs hamp
    _ = bfac * Lam0 P C_W' G0 * iv
          * Real.exp (-((P.lam1 - lam P 0) / 2 * x ^ P.sstar)) := by rw [Lam0]; ring

/-- **The transported kernel `M^♭(t,τ,k)` is majorized by a convolution kernel.**

`⟨t⟩^b𝒜(t;k,kt)·|K^♭_ε(t−τ,k) − K(t−τ,k)| ≤ m_k(t−τ)·⟨τ⟩^b𝒜(τ;k,kτ)`,

with `m_k` a function of `t−τ` alone. Written in multiplied form rather than as the source's
ratio `M^♭`, because that is what the causal-convolution step consumes and it avoids a division.
`eq:P11-ratio-again` supplies the weight ratio and `lem:P11-Kflat-diff` the kernel difference; the
`Π₁` absorption merges them. -/
theorem weighted_kernel_le (P : LDParameters d) {ε C_W' G0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ))
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    {k : LatticeVec d} (hk : k ≠ 0) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t) :
    jbr t ^ P.b * streamSymbolA P t k
        * ‖Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k‖
      ≤ defKernelMaj P C_W' G0 ε k (t - tau)
          * (jbr tau ^ P.b * streamSymbolA P tau k) := by
  classical
  have hdt : (0 : ℝ) ≤ t - tau := by linarith
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hiv : (0 : ℝ) ≤ (latticeNorm k)⁻¹ := inv_nonneg.mpr hkpos.le
  set x : ℝ := latticeNorm k * (t - tau) with hxdef
  have hx0 : (0 : ℝ) ≤ x := by rw [hxdef]; positivity
  have hB : (1 : ℝ) ≤ jbr x := one_le_jbr x
  have hG : (0 : ℝ) ≤ G0 := by
    have h0' := hG0 0
    have hnn : (0 : ℝ) ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
        * (‖f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖gradf0hat 0‖) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _))
    linarith
  have hCW : (0 : ℝ) ≤ C_W' := by
    by_contra hcon
    have hneg : C_W' < 0 := not_le.mp hcon
    have hpow : (0 : ℝ) < latticeNorm k ^ (-2 : ℝ) := Real.rpow_pos_of_pos hkpos _
    nlinarith [norm_nonneg (W k), hW' k hk, hpow, hneg]
  have hmax : GammaStarMoment d 1 0 P.lam1 P.sstar
      ≤ max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1 := le_max_left _ _
  have hone : (1 : ℝ) ≤ max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1 := le_max_right _ _
  have hGam : (0 : ℝ) ≤ GammaStarMoment d 1 0 P.lam1 P.sstar := GammaStarMoment_nonneg _ _ _ _ _
  have hpowle : jbr x ^ (P.sigma + P.b) ≤ jbr x ^ (P.sigma + P.b + 1) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hpownn : (0 : ℝ) ≤ jbr x ^ (P.sigma + P.b) := Real.rpow_nonneg (jbr_pos x).le _
  have hpownn1 : (0 : ℝ) ≤ jbr x ^ (P.sigma + P.b + 1) := Real.rpow_nonneg (jbr_pos x).le _
  have hR := weight_ratio_le P hk h0 hle
  rw [← hxdef] at hR
  have hAτ : (0 : ℝ) < jbr tau ^ P.b * streamSymbolA P tau k :=
    Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P tau k
  have hRnn : (0 : ℝ) ≤ 2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b)
      * Real.exp (lam P 0 * jbr x ^ P.sstar) := by
    have h2 : (0 : ℝ) < 2 ^ (P.sigma + P.b) := Real.rpow_pos_of_pos two_pos _
    positivity
  have hmain : ∀ Br : ℝ,
      ‖Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k‖
          ≤ Br * (latticeNorm k)⁻¹ * Real.exp (-(P.lam1 * jbr x ^ P.sstar)) →
      (2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b)
            * Real.exp (lam P 0 * jbr x ^ P.sstar))
          * (Br * (latticeNorm k)⁻¹ * Real.exp (-(P.lam1 * jbr x ^ P.sstar)))
          ≤ defKernelMaj P C_W' G0 ε k (t - tau) →
      jbr t ^ P.b * streamSymbolA P t k
          * ‖Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k‖
        ≤ defKernelMaj P C_W' G0 ε k (t - tau)
            * (jbr tau ^ P.b * streamSymbolA P tau k) := by
    intro Br hD hfin
    calc jbr t ^ P.b * streamSymbolA P t k
            * ‖Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k‖
        ≤ (2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b)
              * Real.exp (lam P 0 * jbr x ^ P.sstar)
              * (jbr tau ^ P.b * streamSymbolA P tau k))
            * (Br * (latticeNorm k)⁻¹ * Real.exp (-(P.lam1 * jbr x ^ P.sstar))) :=
          mul_le_mul hR hD (norm_nonneg _) (mul_nonneg hRnn hAτ.le)
      _ = ((2 ^ (P.sigma + P.b) * jbr x ^ (P.sigma + P.b)
              * Real.exp (lam P 0 * jbr x ^ P.sstar))
            * (Br * (latticeNorm k)⁻¹ * Real.exp (-(P.lam1 * jbr x ^ P.sstar))))
            * (jbr tau ^ P.b * streamSymbolA P tau k) := by ring
      _ ≤ defKernelMaj P C_W' G0 ε k (t - tau)
            * (jbr tau ^ P.b * streamSymbolA P tau k) :=
          mul_le_mul_of_nonneg_right hfin hAτ.le
  have hD0 := norm_Kflat_sub_Kern_le P hε0 hε1 W hW' hgrad hG0 hk hdt
  rw [← hxdef] at hD0
  by_cases hcut : latticeNorm k ≤ ε⁻¹
  · rw [if_pos hcut] at hD0
    have hBr : jbr x ^ (P.sigma + P.b)
          * (ε * C_W' * G0 * GammaStarMoment d 1 0 P.lam1 P.sstar)
        ≤ ε * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
            * jbr x ^ (P.sigma + P.b + 1) := by
      have hstep : jbr x ^ (P.sigma + P.b) * GammaStarMoment d 1 0 P.lam1 P.sstar
          ≤ jbr x ^ (P.sigma + P.b + 1) * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1 :=
        mul_le_mul hpowle hmax hGam hpownn1
      have hcnn : (0 : ℝ) ≤ ε * (C_W' * G0) := by positivity
      calc jbr x ^ (P.sigma + P.b) * (ε * C_W' * G0 * GammaStarMoment d 1 0 P.lam1 P.sstar)
          = (ε * (C_W' * G0))
              * (jbr x ^ (P.sigma + P.b) * GammaStarMoment d 1 0 P.lam1 P.sstar) := by ring
        _ ≤ (ε * (C_W' * G0))
              * (jbr x ^ (P.sigma + P.b + 1)
                  * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1) :=
            mul_le_mul_of_nonneg_left hstep hcnn
        _ = ε * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
              * jbr x ^ (P.sigma + P.b + 1) := by ring
    have haux := transported_le_aux P hCW hG hx0 hiv hε0.le hBr
    refine hmain _ hD0 ?_
    rw [defKernelMaj, if_pos hcut, ← hxdef]
    exact haux
  · rw [if_neg hcut] at hD0
    have hsplit : jbr x ^ (P.sigma + P.b + 1)
        = jbr x ^ (P.sigma + P.b) * jbr x := by
      rw [Real.rpow_add (jbr_pos x), Real.rpow_one]
    have hBr : jbr x ^ (P.sigma + P.b) * (C_W' * G0 * jbr x)
        ≤ 1 * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
            * jbr x ^ (P.sigma + P.b + 1) := by
      have hcnn : (0 : ℝ) ≤ C_W' * G0 := by positivity
      calc jbr x ^ (P.sigma + P.b) * (C_W' * G0 * jbr x)
          = (C_W' * G0) * (jbr x ^ (P.sigma + P.b) * jbr x) := by ring
        _ = (C_W' * G0) * jbr x ^ (P.sigma + P.b + 1) := by rw [← hsplit]
        _ ≤ (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
              * jbr x ^ (P.sigma + P.b + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpownn1
            nlinarith [hone, hcnn]
        _ = 1 * (C_W' * G0 * max (GammaStarMoment d 1 0 P.lam1 P.sstar) 1)
              * jbr x ^ (P.sigma + P.b + 1) := by ring
    have haux := transported_le_aux P hCW hG hx0 hiv zero_le_one hBr
    refine hmain _ hD0 ?_
    rw [defKernelMaj, if_neg hcut, ← hxdef]
    exact haux

/-! ## The kernel's `L¹` mass -/

/-- The amplitude of the transported kernel: its value at `u = 0` and its sup on `[0,∞)`. -/
noncomputable def defAmp (P : LDParameters d) (C_W' G0 ε : ℝ) (k : LatticeVec d) : ℝ :=
  (if latticeNorm k ≤ ε⁻¹ then ε else 1) * Lam0 P C_W' G0 * (latticeNorm k)⁻¹

theorem defKernelMaj_eq (P : LDParameters d) (C_W' G0 ε : ℝ) (k : LatticeVec d) (u : ℝ) :
    defKernelMaj P C_W' G0 ε k u
      = defAmp P C_W' G0 ε k
        * Real.exp (-((P.lam1 - lam P 0) / 2 * (latticeNorm k * u) ^ P.sstar)) := rfl

theorem defAmp_nonneg (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W') (hG : 0 ≤ G0)
    (hε0 : 0 < ε) (k : LatticeVec d) : 0 ≤ defAmp P C_W' G0 ε k := by
  have hbf : (0 : ℝ) ≤ if latticeNorm k ≤ ε⁻¹ then ε else 1 := by
    split
    · exact hε0.le
    · exact zero_le_one
  have hL : (0 : ℝ) ≤ Lam0 P C_W' G0 := Lam0_nonneg P hCW hG
  have hiv : (0 : ℝ) ≤ (latticeNorm k)⁻¹ := inv_nonneg.mpr (latticeNorm_nonneg k)
  rw [defAmp]
  positivity

theorem defKernelMaj_le_defAmp (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) (k : LatticeVec d) {u : ℝ} (hu : 0 ≤ u) :
    defKernelMaj P C_W' G0 ε k u ≤ defAmp P C_W' G0 ε k := by
  have hA : (0 : ℝ) ≤ defAmp P C_W' G0 ε k := defAmp_nonneg P hCW hG hε0 k
  have hexp : Real.exp (-((P.lam1 - lam P 0) / 2 * (latticeNorm k * u) ^ P.sstar)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hc : (0 : ℝ) < (P.lam1 - lam P 0) / 2 := by
      have := lam1_sub_lam_zero_pos P; linarith
    have hx : (0 : ℝ) ≤ (latticeNorm k * u) ^ P.sstar :=
      Real.rpow_nonneg (mul_nonneg (latticeNorm_nonneg k) hu) _
    nlinarith
  rw [defKernelMaj_eq]
  nlinarith [hA, hexp, (Real.exp_pos (-((P.lam1 - lam P 0) / 2 * (latticeNorm k * u) ^ P.sstar)))]

theorem continuous_defKernelMaj (P : LDParameters d) (C_W' G0 ε : ℝ) (k : LatticeVec d) :
    Continuous (defKernelMaj P C_W' G0 ε k) := by
  have hrp : Continuous fun u : ℝ => (latticeNorm k * u) ^ P.sstar := by
    have h1 : Continuous fun y : ℝ => y ^ P.sstar :=
      continuous_iff_continuousAt.mpr fun y =>
        Real.continuousAt_rpow_const y P.sstar (Or.inr (sstar_pos P).le)
    exact h1.comp (continuous_const.mul continuous_id)
  have : Continuous fun u : ℝ =>
      Real.exp (-((P.lam1 - lam P 0) / 2 * (latticeNorm k * u) ^ P.sstar)) :=
    Real.continuous_exp.comp ((hrp.const_mul _).neg)
  exact this.const_mul _

theorem integrableOn_defKernelMaj (P : LDParameters d) {C_W' G0 ε : ℝ} {k : LatticeVec d}
    (hk : k ≠ 0) : IntegrableOn (defKernelMaj P C_W' G0 ε k) (Set.Ioi 0) := by
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hc : (0 : ℝ) < (P.lam1 - lam P 0) / 2 := by
    have := lam1_sub_lam_zero_pos P; linarith
  have hb : (0 : ℝ) < (P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar := by
    have := Real.rpow_pos_of_pos hkpos P.sstar
    positivity
  have hbase : IntegrableOn
      (fun u : ℝ => Real.exp (-((P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar * u ^ P.sstar)))
      (Set.Ioi 0) := integrableOn_exp_neg_mul_rpow hb (sstar_pos P)
  have hscaled : IntegrableOn (fun u : ℝ => defAmp P C_W' G0 ε k
      * Real.exp (-((P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar * u ^ P.sstar)))
      (Set.Ioi 0) := hbase.const_mul _
  refine MeasureTheory.Integrable.congr hscaled ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) < u := hu
  rw [defKernelMaj_eq]
  congr 2
  rw [Real.mul_rpow hkpos.le hu0.le]
  ring

/-- **The kernel mass, and the two branches.**

`∫_0^∞ m_k(u) du = bfac·|k|^{-2}·C^♭_def ≤ ε·C^♭_def`, where `bfac = ε` below the cutoff and `1`
above it.

⚠ **The exponent is `|k|^{-2}`, re-derived, not the `|k|^{-1-1/s_*}` of the source's intermediate
display**: the prefactor contributes one `|k|^{-1}` and the substitution
`y = ((λ₁−λ̄)/2)(|k|u)^{s_*}` contributes a second. The theorem is unaffected — both branches
still give `≤ ε` — and the argument even gets simpler: the low branch needs only `|k| ≥ 1` and the
high branch only `|k| > 1/ε` with `ε ≤ 1`, with no appeal to `1 + 1/s_* ≥ 2`. -/
theorem integral_defKernelMaj_le (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : LatticeVec d} (hk : k ≠ 0) :
    (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u) ≤ ε * CdefFlat P C_W' G0 := by
  have hkge : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one hkge
  have hp : (0 : ℝ) < P.sstar := sstar_pos P
  have hc : (0 : ℝ) < (P.lam1 - lam P 0) / 2 := by
    have := lam1_sub_lam_zero_pos P; linarith
  have hkrp : (0 : ℝ) < latticeNorm k ^ P.sstar := Real.rpow_pos_of_pos hkpos _
  have hb : (0 : ℝ) < (P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar := by positivity
  -- the integral, in closed form
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u)
      = ∫ u in Set.Ioi (0 : ℝ), defAmp P C_W' G0 ε k
          * Real.exp (-((P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar) * u ^ P.sstar) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) < u := hu
    rw [defKernelMaj_eq]
    congr 2
    rw [Real.mul_rpow hkpos.le hu0.le]
    ring
  have hpull : (∫ u in Set.Ioi (0 : ℝ), defAmp P C_W' G0 ε k
        * Real.exp (-((P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar) * u ^ P.sstar))
      = defAmp P C_W' G0 ε k * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-((P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar) * u ^ P.sstar) :=
    MeasureTheory.integral_const_mul _ _
  have hgamma := integral_exp_neg_mul_rpow (p := P.sstar)
    (b := (P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar) hp hb
  -- `b^{-1/p} = c^{-1/p}·|k|^{-1}`
  have hbrpow : ((P.lam1 - lam P 0) / 2 * latticeNorm k ^ P.sstar) ^ (-1 / P.sstar)
      = ((P.lam1 - lam P 0) / 2) ^ (-1 / P.sstar) * (latticeNorm k)⁻¹ := by
    rw [Real.mul_rpow hc.le hkrp.le, ← Real.rpow_mul hkpos.le]
    congr 1
    rw [show P.sstar * (-1 / P.sstar) = -1 by field_simp]
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one]
  have hcinv : ((P.lam1 - lam P 0) / 2) ^ (-1 / P.sstar)
      = (2 / (P.lam1 - lam P 0)) ^ (1 / P.sstar) := by
    rw [show (-1 : ℝ) / P.sstar = -(1 / P.sstar) by ring, Real.rpow_neg hc.le,
      ← Real.inv_rpow hc.le]
    congr 2
    field_simp
  have hval : (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u)
      = (if latticeNorm k ≤ ε⁻¹ then ε else 1) * ((latticeNorm k)⁻¹ * (latticeNorm k)⁻¹)
        * CdefFlat P C_W' G0 := by
    rw [hcongr, hpull, hgamma, hbrpow, hcinv, defAmp, CdefFlat,
      show (1 : ℝ) / P.sstar + 1 = 1 + 1 / P.sstar by ring]
    ring
  rw [hval]
  have hCd : (0 : ℝ) ≤ CdefFlat P C_W' G0 := by
    have hL : (0 : ℝ) ≤ Lam0 P C_W' G0 := Lam0_nonneg P hCW hG
    have hr : (0 : ℝ) < (2 / (P.lam1 - lam P 0)) ^ (1 / P.sstar) := by
      refine Real.rpow_pos_of_pos ?_ _
      have := lam1_sub_lam_zero_pos P
      positivity
    have hgam : (0 : ℝ) < Real.Gamma (1 + 1 / P.sstar) := by
      refine Real.Gamma_pos_of_pos ?_
      positivity
    rw [CdefFlat]
    positivity
  have hivsq : (0 : ℝ) < (latticeNorm k)⁻¹ := inv_pos.mpr hkpos
  have hkinv : latticeNorm k * (latticeNorm k)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hkpos)
  by_cases hcut : latticeNorm k ≤ ε⁻¹
  · rw [if_pos hcut]
    have hiv1 : (latticeNorm k)⁻¹ ≤ 1 := by
      nlinarith [hkinv, hkge, hivsq,
        mul_nonneg (by linarith : (0 : ℝ) ≤ latticeNorm k - 1) hivsq.le]
    have hsq : (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹ ≤ 1 := by nlinarith [hivsq, hiv1]
    have hkey : (0 : ℝ) ≤ (ε * CdefFlat P C_W' G0)
        * (1 - (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [hkey]
  · rw [if_neg hcut]
    have hlt : ε⁻¹ < latticeNorm k := not_le.mp hcut
    have hepsinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hε0)
    have h3 : (1 : ℝ) < ε * latticeNorm k := by
      have h2 : ε * ε⁻¹ < ε * latticeNorm k := mul_lt_mul_of_pos_left hlt hε0
      linarith [hepsinv, h2]
    have hivlt : (latticeNorm k)⁻¹ < ε := by
      nlinarith [mul_lt_mul_of_pos_right h3 hivsq, hkinv]
    have hsq : (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹ ≤ ε := by
      nlinarith [hivsq, hivlt, hε1, hε0]
    have hkey : (0 : ℝ) ≤ CdefFlat P C_W' G0
        * (ε - (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹) :=
      mul_nonneg hCd (by linarith)
    nlinarith [hkey]

/-- The kernel mass in the form `Volterra.volterra_absorption_Lp` consumes. -/
theorem eLpNorm_defKernelMaj_le (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : LatticeVec d} (hk : k ≠ 0) :
    eLpNorm (defKernelMaj P C_W' G0 ε k) 1 (volume.restrict (Set.Ioi 0))
      ≤ ENNReal.ofReal (ε * CdefFlat P C_W' G0) := by
  have hint : IntegrableOn (defKernelMaj P C_W' G0 ε k) (Set.Ioi 0) :=
    integrableOn_defKernelMaj P hk
  have hnorm : eLpNorm (defKernelMaj P C_W' G0 ε k) 1 (volume.restrict (Set.Ioi 0))
      = ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact Real.norm_of_nonneg (defKernelMaj_nonneg P hCW hG hε0 k u)
  rw [hnorm]
  exact ENNReal.ofReal_le_ofReal (integral_defKernelMaj_le P hCW hG hε0 hε1 hk)

/-! ## `thm:P11-defect-repaired` -/

/-- **The defect term's causal domination** (`thm:P11-defect-repaired`, Step 1), at a single time.

The weighted defect coefficient is dominated by a **causal convolution** against `defKernelMaj`,
a function of the time separation alone:

`|wAbsTrunc H^def (t)| ≤ ∫_{(0,t]} m_k(t−τ)·wAbsTrunc ρ̂ (τ) dτ` .

This is `weighted_kernel_le` integrated against `ρ̂` over the Duhamel window, plus the
integrability bookkeeping the Bochner triangle inequality needs.

Extracted from `Nb_defect_le`'s proof (where it was the local `hdom`) so that a
**pointwise-in-time** consumer can have it too: the `lem:Ptwise` port feeds exactly this
domination to `Limit.ofReal_wAbs_sq_le_of_causal_major` at one fixed `t`, where `Nb_defect_le`
feeds it to `Volterra.volterra_absorption_Lp` over all of them. No statement changed and no proof
step altered; `Nb_defect_le` now calls this lemma.

Regime: every real `t` — off the window `(0,T]` both sides are handled by the indicator branch —
with `0 < ε ≤ 1` and `k ≠ 0`. `hfin` enters only through `memLp_wAbsTrunc`. -/
theorem wAbsTrunc_Hdef_le (P : LDParameters d) {ε C_W' G0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T : ℝ} (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ))
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    {rho Hdef : ℝ → LatticeVec d → ℂ}
    (hrhomeas : ∀ k : LatticeVec d, Measurable fun t => rho t k)
    (hfin : Volterra.Resolvent.Nb P T rho ≠ ⊤)
    (hHdef : ∀ (t : ℝ) (k : LatticeVec d), Hdef t k
      = ∫ tau in Set.Ioc (0 : ℝ) t,
          (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k)
    {k : LatticeVec d} (hk : k ≠ 0) (t : ℝ) :
    ‖Volterra.Resolvent.wAbsTrunc P T Hdef k t‖
      ≤ ∫ tau in Set.Ioc (0 : ℝ) t,
          defKernelMaj P C_W' G0 ε k (t - tau)
            * Volterra.Resolvent.wAbsTrunc P T rho k tau := by
  classical
  have hG : (0 : ℝ) ≤ G0 := by
    have h0' := hG0 0
    have hnn : (0 : ℝ) ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
        * (‖f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖gradf0hat 0‖) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _))
    linarith
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hCW : (0 : ℝ) ≤ C_W' := by
    by_contra hcon
    have hneg : C_W' < 0 := not_le.mp hcon
    have hpow : (0 : ℝ) < latticeNorm k ^ (-2 : ℝ) := Real.rpow_pos_of_pos hkpos _
    nlinarith [norm_nonneg (W k), hW' k hk, hpow, hneg]
  have hfink : Volterra.Resolvent.NbSqMode P T rho k ≠ ∞ :=
    Volterra.Resolvent.NbSqMode_ne_top P hfin hk
  have hmemG : MemLp (Volterra.Resolvent.wAbsTrunc P T rho k) 2 (volume.restrict (Set.Ioi 0)) :=
    Volterra.Resolvent.memLp_wAbsTrunc P (hrhomeas k) hfink
  have hRHS0 : (0 : ℝ) ≤ ∫ tau in Set.Ioc (0 : ℝ) t,
      defKernelMaj P C_W' G0 ε k (t - tau)
        * Volterra.Resolvent.wAbsTrunc P T rho k tau :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun tau =>
      mul_nonneg (defKernelMaj_nonneg P hCW hG hε0 k _)
        (Volterra.Resolvent.wAbsTrunc_nonneg P T rho k tau))
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
  swap
  · rw [Volterra.Resolvent.wAbsTrunc, Set.indicator_of_notMem ht, norm_zero]
    exact hRHS0
  rw [Real.norm_of_nonneg (Volterra.Resolvent.wAbsTrunc_nonneg P T Hdef k t),
    Volterra.Resolvent.wAbsTrunc_apply ht]
  obtain ⟨ht0, htT⟩ := ht
  haveI hfinm : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hW1 : IntegrableOn (Volterra.Resolvent.wAbsTrunc P T rho k) (Set.Ioc 0 t) := by
    have h2 : MemLp (Volterra.Resolvent.wAbsTrunc P T rho k) 2
        (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      have h := hmemG.restrict (Set.Ioc (0 : ℝ) t)
      rwa [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self] at h
    exact h2.integrable (by norm_num)
  have hint : IntegrableOn (fun tau => defKernelMaj P C_W' G0 ε k (t - tau)
      * Volterra.Resolvent.wAbsTrunc P T rho k tau) (Set.Ioc 0 t) := by
    refine hW1.bdd_mul (c := defAmp P C_W' G0 ε k)
      (((continuous_defKernelMaj P C_W' G0 ε k).comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
    rw [Real.norm_of_nonneg (defKernelMaj_nonneg P hCW hG hε0 k _)]
    exact defKernelMaj_le_defAmp P hCW hG hε0 k (by linarith [htau.2])
  have hWt : (0 : ℝ) ≤ jbr t ^ P.b * streamSymbolA P t k :=
    (Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P t k).le
  calc Volterra.Resolvent.wAbs P Hdef k t
      = jbr t ^ P.b * streamSymbolA P t k
          * ‖∫ tau in Set.Ioc (0 : ℝ) t,
              (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k‖ := by
        rw [Volterra.Resolvent.wAbs_def, hHdef t k]
    _ ≤ jbr t ^ P.b * streamSymbolA P t k
          * ∫ tau in Set.Ioc (0 : ℝ) t,
              ‖(Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hWt
    _ = ∫ tau in Set.Ioc (0 : ℝ) t, jbr t ^ P.b * streamSymbolA P t k
            * ‖(Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k‖ :=
        (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ ∫ tau in Set.Ioc (0 : ℝ) t, defKernelMaj P C_W' G0 ε k (t - tau)
            * Volterra.Resolvent.wAbsTrunc P T rho k tau := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun tau => ?_) hint ?_
        · exact mul_nonneg hWt (norm_nonneg _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
        obtain ⟨htau0, htaut⟩ := htau
        have hsub : Volterra.Resolvent.wAbsTrunc P T rho k tau
            = Volterra.Resolvent.wAbs P rho k tau :=
          Volterra.Resolvent.wAbsTrunc_apply (Set.mem_Ioc.mpr ⟨htau0, by linarith⟩) rho k
        rw [hsub, Volterra.Resolvent.wAbs_def, norm_mul]
        have hstep := weighted_kernel_le P hε0 hε1 W hW' hgrad hG0 hk htau0.le htaut
        calc jbr t ^ P.b * streamSymbolA P t k
                * (‖Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k‖ * ‖rho tau k‖)
            = (jbr t ^ P.b * streamSymbolA P t k
                * ‖Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k‖)
                * ‖rho tau k‖ := by ring
          _ ≤ (defKernelMaj P C_W' G0 ε k (t - tau)
                * (jbr tau ^ P.b * streamSymbolA P tau k)) * ‖rho tau k‖ :=
              mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
          _ = defKernelMaj P C_W' G0 ε k (t - tau)
                * (jbr tau ^ P.b * streamSymbolA P tau k * ‖rho tau k‖) := by ring

/-- **`thm:P11-defect-repaired` (`eq:P11-defect-repaired`, `eq:P11-Cdefflat`) — P11 item 28.**

`N_b[H^def](T) ≤ C^♭_def·ε·N_b[ρ̂_ε](T)`,

with `C^♭_def` independent of `T`, of `ε ∈ (0,1]` and of `k`. **This is the closure step and the
only place the `ε` appears.**

`rem:P11-two-branches` is the whole idea: `K` *is* small at high `|k|` — its weighted Schur norm
carries `|k|^{-2}` — and it is **not** small at large `t`, where `∫_0^∞|K(u,k)|du` is a fixed
positive number. So discarding `|k| > 1/ε` costs `O(ε²)` while discarding `ε|k|t ≳ 1` would cost
`O(1)`. Everything else in this packet is bookkeeping around that one asymmetry.

**Route.** The transported kernel `M^♭(t,τ,k)` is majorized by `m_k(t−τ)`, a function of the time
separation alone (`weighted_kernel_le`), so the step is a *causal convolution* and P10's own
`Volterra.volterra_absorption_Lp` (`L¹ ∗ L² → L²`) applies per mode, with `‖m_k‖_{L¹(0,∞)}` in
place of the source's `√(AB)`. For a convolution kernel the Schur row and column suprema are both
equal to that `L¹` mass, so this is the source's Schur test with the two suprema computed once
instead of twice — the same constant, not a weaker one.

`hfin` is the source's `Rho_ε(T) < ∞`; it enters only through `memLp_wAbsTrunc`, i.e. to put each
mode slice of `ρ̂_ε` in `L²(0,T)`. `hHdef` is the naming hypothesis for `eq:P11-Hdef-flat`, the
same pattern as `hHin` (item 14) and `hsplit` (item 22). -/
theorem Nb_defect_le (P : LDParameters d) {ε C_W' G0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℝ}
    (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ))
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    {rho Hdef : ℝ → LatticeVec d → ℂ}
    (hrhomeas : ∀ k : LatticeVec d, Measurable fun t => rho t k)
    (hfin : Volterra.Resolvent.Nb P T rho ≠ ⊤)
    (hHdef : ∀ (t : ℝ) (k : LatticeVec d), Hdef t k
      = ∫ tau in Set.Ioc (0 : ℝ) t,
          (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k) :
    Volterra.Resolvent.Nb P T Hdef
      ≤ ENNReal.ofReal (CdefFlat P C_W' G0 * ε) * Volterra.Resolvent.Nb P T rho := by
  classical
  have hG : (0 : ℝ) ≤ G0 := by
    have h0' := hG0 0
    have hnn : (0 : ℝ) ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
        * (‖f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖gradf0hat 0‖) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _))
    linarith
  refine Volterra.Resolvent.Nb_le_of_mode_le P fun k hk => ?_
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hCW : (0 : ℝ) ≤ C_W' := by
    by_contra hcon
    have hneg : C_W' < 0 := not_le.mp hcon
    have hpow : (0 : ℝ) < latticeNorm k ^ (-2 : ℝ) := Real.rpow_pos_of_pos hkpos _
    nlinarith [norm_nonneg (W k), hW' k hk, hpow, hneg]
  have hfink : Volterra.Resolvent.NbSqMode P T rho k ≠ ∞ :=
    Volterra.Resolvent.NbSqMode_ne_top P hfin hk
  have hmemG : MemLp (Volterra.Resolvent.wAbsTrunc P T rho k) 2 (volume.restrict (Set.Ioi 0)) :=
    Volterra.Resolvent.memLp_wAbsTrunc P (hrhomeas k) hfink
  have hmemK : MemLp (defKernelMaj P C_W' G0 ε k) 1 (volume.restrict (Set.Ioi 0)) :=
    memLp_one_iff_integrable.mpr (integrableOn_defKernelMaj P hk)
  have habs := Volterra.volterra_absorption_Lp (p := 2) (by norm_num) hmemK hmemG
  -- the pointwise domination, at every `t`
  have hdom : ∀ t : ℝ, ‖Volterra.Resolvent.wAbsTrunc P T Hdef k t‖
      ≤ ∫ tau in Set.Ioc (0 : ℝ) t,
          defKernelMaj P C_W' G0 ε k (t - tau)
            * Volterra.Resolvent.wAbsTrunc P T rho k tau := fun t =>
    wAbsTrunc_Hdef_le P hε0 hε1 W hW' hgrad hG0 hrhomeas hfin hHdef hk t
  rw [← Volterra.Resolvent.eLpNorm_wAbsTrunc P T rho k hmemG.aestronglyMeasurable]
  calc Volterra.Resolvent.NbSqMode P T Hdef k ^ (1 / 2 : ℝ)
      ≤ eLpNorm (fun t => ∫ tau in Set.Ioc (0 : ℝ) t,
            defKernelMaj P C_W' G0 ε k (t - tau)
              * Volterra.Resolvent.wAbsTrunc P T rho k tau) 2
          (volume.restrict (Set.Ioi 0)) :=
        Volterra.Resolvent.NbSqMode_rpow_le_of_ae_norm_le P T Hdef k
          habs.1.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
    _ ≤ eLpNorm (defKernelMaj P C_W' G0 ε k) 1 (volume.restrict (Set.Ioi 0))
          * eLpNorm (Volterra.Resolvent.wAbsTrunc P T rho k) 2
              (volume.restrict (Set.Ioi 0)) := habs.2
    _ ≤ ENNReal.ofReal (ε * CdefFlat P C_W' G0)
          * eLpNorm (Volterra.Resolvent.wAbsTrunc P T rho k) 2
              (volume.restrict (Set.Ioi 0)) :=
        mul_le_mul' (eLpNorm_defKernelMaj_le P hCW hG hε0 hε1 hk) le_rfl
    _ = ENNReal.ofReal (CdefFlat P C_W' G0 * ε)
          * eLpNorm (Volterra.Resolvent.wAbsTrunc P T rho k) 2
              (volume.restrict (Set.Ioi 0)) := by rw [mul_comm ε]

end LandauDamping.Density
