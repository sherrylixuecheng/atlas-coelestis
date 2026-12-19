import Mathlib
import LandauDamping.Gevrey.Bracket

/-!
# The Gevrey radius `lam t` and its calculus

Derivative, monotonicity, limit and time-gap facts for the Gevrey radius

`lam P t = lamInf + a * delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - a)`

of `LandauDamping.Parameters`. This is P09's **derivative-first** radius `λ†`
(`eq:P09-lamdagger`), adopted by the P09 Slice B packet as the resolution of register entry
`DEC-10`; it is *not* P01's closed form `lamInf + delta * ⟨t⟩^(-a)`.

## What the redefinition changed here

* `hasDerivAt_lam` is now an **FTC-2** statement — the derivative `-(a·δ·⟨t⟩^{-1-a})` is the
  specification of `λ†`, not a chain rule through an `rpow` (`eq:P09-lamdagger-deriv`).
* `neg_deriv_lam_ge` is the point of the packet: the absorption hypothesis `(Λ)`
  `c_λ·⟨t⟩^{-2} ≤ -λ̇(t)` holds at **every** `t ≥ 0`, including `t = 0`, with `c_λ = a·δ`
  (`eq:P09-lamdagger-Lambda`). Under P01's radius it is false at the origin for every `c_λ > 0`,
  which is what `DEC-10` was filed about.
* `deriv_lam_eq_zero_iff` is **gone**: it said `λ̇(t) = 0 ↔ t = 0` and is false for `λ†`
  (`λ̇†(0) = -a·δ ≠ 0`). It had no consumers.
* `lam_le_lam_zero` and `lam_lt_lam1` are now **gated at `0 ≤ t`**. `λ†` is strictly decreasing
  on all of `ℝ`, so below the origin the tail integral — and with it `λ†` — grows without bound.
* `lam_sub_ge_timegap` is restated ungated in the integral form of `eq:P09-gap`, which resolves
  P03's human issue `A-timegap-small-t-gating` in the favourable direction. The **old** `t ≥ 1`
  shape survives as `lam_sub_ge_timegap_quarter` and the old fallback as
  `lam_sub_ge_timegap_fallback`, both proved through `lam_sub_ge_delta_mul_jbr_rpow_sub`: on
  `[0,∞)` the new integrand dominates the old one pointwise, so `λ†`'s decrement dominates the
  decrement of P01's profile and every landed consumer keeps its bound verbatim.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/GevreyRadius.lean` at TestProject tag
`phase4-reference`. The generic `jbr` inequalities that used to live here moved to
`LandauDamping/Gevrey/Bracket.lean` in the P09 Slice B packet; what remains is the `lam`
calculus, re-proved against the new definition.
-/

namespace LandauDamping

open Filter Topology MeasureTheory

/-! ## The tail integral and the fundamental theorem of calculus -/

/-- **Tail integral as a constant minus an interval integral.** For a globally integrable `f`,
`∫_{(t,∞)} f = ∫_{(0,∞)} f - ∫_0^t f`, uniformly in the sign of `t`: for `t ≥ 0` the two tails
differ by `∫_{(0,t]}`, and for `t ≤ 0` by `-∫_{(t,0]}`, which is exactly the orientation the
interval integral supplies. This is what turns the `t`-dependence of `lam` into a shape FTC-2
applies to. -/
theorem integral_Ioi_eq_sub_intervalIntegral {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ u in Set.Ioi t, f u) = (∫ u in Set.Ioi (0 : ℝ), f u) - ∫ u in (0 : ℝ)..t, f u := by
  rcases le_or_gt 0 t with ht | ht
  · have hunion : (∫ u in Set.Ioi (0 : ℝ), f u)
        = (∫ u in Set.Ioc (0 : ℝ) t, f u) + ∫ u in Set.Ioi t, f u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          hf.integrableOn hf.integrableOn]
    rw [intervalIntegral.integral_of_le ht]
    linarith
  · have ht' : t ≤ 0 := ht.le
    have hunion : (∫ u in Set.Ioi t, f u)
        = (∫ u in Set.Ioc t (0 : ℝ), f u) + ∫ u in Set.Ioi (0 : ℝ), f u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht',
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          hf.integrableOn hf.integrableOn]
    rw [intervalIntegral.integral_of_ge ht']
    linarith

/-- The integrand of `lam` is continuous (`⟨·⟩ > 0`, so the negative `rpow` is). -/
theorem continuous_lam_integrand {d : ℕ} (P : LDParameters d) :
    Continuous (fun u : ℝ => jbr u ^ (-1 - P.a)) := by
  have hcont_jbr : Continuous (fun r : ℝ => jbr r) := by
    have hEq : (fun r : ℝ => jbr r) = fun r : ℝ => Real.sqrt (1 + r ^ 2) := funext jbr_real
    rw [hEq]; fun_prop
  exact hcont_jbr.rpow_const (fun r => Or.inl (jbr_pos r).ne')

/-- The integrand of `lam` is globally integrable (`-1 - a < -1`, which is `P.ha_lo`). -/
theorem integrable_jbr_rpow_radius {d : ℕ} (P : LDParameters d) :
    Integrable (fun u : ℝ => jbr u ^ (-1 - P.a)) :=
  integrable_jbr_rpow (by linarith [P.ha_lo] : (-1 : ℝ) - P.a < -1)

/-- **`eq:P09-lamdagger-deriv`, the specification of `λ†`.** `λ̇†(t) = -(a·δ·⟨t⟩^{-1-a})` at every
real `t`.

This is the whole reason the P09 gate preferred the derivative-first radius over P08's Repair 1:
the derivative is *given*, and discharging it is FTC-2 on a continuous integrand
(`intervalIntegral.integral_hasDerivAt_right`) rather than a chain rule through an `rpow`. The
sign comes from the **orientation**: `∫_{(t,∞)}` loses mass as `t` grows, so the tail is written
as `∫_{(0,∞)} - ∫_0^t` (`integral_Ioi_eq_sub_intervalIntegral`) and the minus sign is the
subtraction's. -/
theorem hasDerivAt_lam {d : ℕ} (P : LDParameters d) (t : ℝ) :
    HasDerivAt (lam P) (-(P.a * P.delta * jbr t ^ (-1 - P.a))) t := by
  have hint : Integrable (fun u : ℝ => jbr u ^ (-1 - P.a)) := integrable_jbr_rpow_radius P
  have hcont : Continuous (fun u : ℝ => jbr u ^ (-1 - P.a)) := continuous_lam_integrand P
  have hFTC : HasDerivAt (fun r : ℝ => ∫ u in (0 : ℝ)..r, jbr u ^ (-1 - P.a))
      (jbr t ^ (-1 - P.a)) t :=
    intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
      (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt
  have heq : lam P = fun r : ℝ =>
      (P.lamInf + P.a * P.delta * ∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a))
        - P.a * P.delta * ∫ u in (0 : ℝ)..r, jbr u ^ (-1 - P.a) := by
    funext r
    rw [lam_def, integral_Ioi_eq_sub_intervalIntegral hint r]
    ring
  rw [heq]
  exact (hFTC.const_mul (P.a * P.delta)).const_sub _

/-- The derivative value of `lam`, in `deriv` form. -/
theorem deriv_lam_eq {d : ℕ} (P : LDParameters d) (t : ℝ) :
    deriv (lam P) t = -(P.a * P.delta * jbr t ^ (-1 - P.a)) :=
  (hasDerivAt_lam P t).deriv

/-- The Gevrey radius is differentiable everywhere. -/
theorem differentiable_lam {d : ℕ} (P : LDParameters d) : Differentiable ℝ (lam P) :=
  fun t => (hasDerivAt_lam P t).differentiableAt

/-- `lam P` is continuous. Moved here from `Echo/Defs.lean` by the P09 Slice B packet: it is a
fact about the P01 radius, and consumers outside the `Echo/` tree need it. -/
theorem continuous_lam {d : ℕ} (P : LDParameters d) : Continuous (fun r : ℝ => lam P r) :=
  (differentiable_lam P).continuous

/-- The derivative of `lam` is nonpositive at **every** real `t`: the value
`-(a·δ·⟨t⟩^{-1-a})` is manifestly `≤ 0`. -/
theorem deriv_lam_nonpos' {d : ℕ} (P : LDParameters d) (t : ℝ) : deriv (lam P) t ≤ 0 := by
  rw [deriv_lam_eq]
  have h : 0 ≤ P.a * P.delta * jbr t ^ (-1 - P.a) :=
    mul_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (Real.rpow_pos_of_pos (jbr_pos t) _).le
  linarith

set_option linter.unusedVariables false in
/-- **MR2, sign.** `λ'(t) ≤ 0` for `t ≥ 0`. The hypothesis is no longer needed
(`deriv_lam_nonpos'` holds at every real `t`); it is kept so that the landed call sites do not
move. -/
theorem deriv_lam_nonpos {d : ℕ} (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t) :
    deriv (lam P) t ≤ 0 := deriv_lam_nonpos' P t

set_option linter.unusedVariables false in
/-- **`eq:P09-lamdagger-Lambda` — the absorption hypothesis `(Λ)`, and the point of this packet.**

`a·δ·⟨t⟩^{-2} ≤ -λ̇†(t)` for every `t ≥ 0`, i.e. `(Λ)` holds with `c_λ = a·δ`, uniformly in the
time horizon. After `deriv_lam_eq` the claim is `⟨t⟩^{-2} ≤ ⟨t⟩^{-1-a}`, which is
`Real.rpow_le_rpow_of_exponent_le` on the base `⟨t⟩ ≥ 1` at `-2 ≤ -1 - a`, i.e. at `a ≤ 1`
(`P.ha_hi`).

Under P01's closed-form radius this is **false at `t = 0`** for every `c_λ > 0`, which is
register entry `DEC-10` and P08's flag F1.

The `0 ≤ t` hypothesis is `(Λ)`'s own regime and is kept for that reason, even though `λ†`'s
derivative bound happens to hold at every real `t`. -/
theorem neg_deriv_lam_ge {d : ℕ} (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t) :
    P.a * P.delta * jbr t ^ (-2 : ℝ) ≤ -deriv (lam P) t := by
  rw [deriv_lam_eq, neg_neg]
  have hexp : jbr t ^ (-2 : ℝ) ≤ jbr t ^ (-1 - P.a) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_jbr t) (by linarith [P.ha_hi])
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg P.ha_lo.le P.hdelta.le)

/-! ## Monotonicity, bounds and the limit -/

/-- `λ†` is antitone on **all** of `ℝ` (its derivative is negative everywhere), which is strictly
more than P01's radius gave. -/
theorem antitone_lam {d : ℕ} (P : LDParameters d) : Antitone (lam P) :=
  antitone_of_deriv_nonpos (differentiable_lam P) (deriv_lam_nonpos' P)

/-- **MR2, monotonicity.** `λ` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_lam {d : ℕ} (P : LDParameters d) : AntitoneOn (lam P) (Set.Ici 0) :=
  (antitone_lam P).antitoneOn _

/-- **MR2, lower bound.** `λ_∞ < λ(t)` for every `t`: the tail integral is strictly positive
(`integral_jbr_rpow_Ioi_pos`) and `a·δ > 0`. -/
theorem lamInf_lt_lam {d : ℕ} (P : LDParameters d) (t : ℝ) : P.lamInf < lam P t := by
  have hpos : 0 < P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) :=
    mul_pos (mul_pos P.ha_lo P.hdelta) (integral_jbr_rpow_Ioi_pos P t)
  rw [lam_def]
  linarith

/-- **MR2, upper bound — now gated at `0 ≤ t`.** `λ(t) ≤ λ(0)` for `t ≥ 0`, by antitonicity.

The gate is *forced*: `λ†` is strictly decreasing on all of `ℝ`, so `λ†(t) > λ†(0)` for `t < 0`
and `λ†(t) → ∞` as `t → -∞`. Every landed consumer has `0 ≤ t` in scope. -/
theorem lam_le_lam_zero {d : ℕ} (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t) : lam P t ≤ lam P 0 :=
  antitone_lam P ht

/-- **MR2, strict upper bound — now gated at `0 ≤ t`.** `λ(t) < λ₁` for `t ≥ 0`, chaining
`lam_le_lam_zero` with `lam_zero_lt_lam1`. The gate is inherited from `lam_le_lam_zero`. -/
theorem lam_lt_lam1 {d : ℕ} (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t) : lam P t < P.lam1 :=
  lt_of_le_of_lt (lam_le_lam_zero P ht) (lam_zero_lt_lam1 P)

/-- **MR2, limit.** `λ(t) → λ_∞` as `t → ∞`: the tail integral of an integrable function tends to
`0`, which after `integral_Ioi_eq_sub_intervalIntegral` is
`MeasureTheory.intervalIntegral_tendsto_integral_Ioi`. -/
theorem tendsto_lam_atTop {d : ℕ} (P : LDParameters d) :
    Tendsto (lam P) atTop (𝓝 P.lamInf) := by
  have hglob : Integrable (fun u : ℝ => jbr u ^ (-1 - P.a)) := integrable_jbr_rpow_radius P
  have h1 : Tendsto (fun t : ℝ => ∫ u in (0 : ℝ)..t, jbr u ^ (-1 - P.a)) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_jbr_rpow_Ioi P 0) tendsto_id
  have h2 : Tendsto (fun t : ℝ => ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a)) atTop (𝓝 0) := by
    have heqf : (fun t : ℝ => ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a))
        = fun t : ℝ => (∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a))
            - ∫ u in (0 : ℝ)..t, jbr u ^ (-1 - P.a) :=
      funext fun t => integral_Ioi_eq_sub_intervalIntegral hglob t
    rw [heqf]
    simpa using (tendsto_const_nhds (x := ∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a))
      (f := (atTop : Filter ℝ))).sub h1
  have hfun : lam P
      = fun t : ℝ => P.lamInf + P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) := rfl
  rw [hfun]
  simpa using (h2.const_mul (P.a * P.delta)).const_add P.lamInf

/-! ## The time gap

Three statements, all lower bounds on the decrement `λ(τ) − λ(t)` for `0 ≤ τ ≤ t`.

`lam_sub_ge_timegap` is P09's `eq:P09-gap`: the natural, **ungated** form for `λ†`, obtained by
bounding the integrand `⟨r⟩^{-1-a}` below by its value at the right endpoint. It resolves P03's
human issue `A-timegap-small-t-gating` — the `1 ≤ t` gate is gone.

The other two are P03's landed shapes, kept verbatim so that the ten call sites of the time gap
need no edit. They are *not* consequences of `eq:P09-gap` (P09's `rem:P09-timegap` records that
the two lower bounds do not dominate each other, the crossover being `(⟨t⟩/⟨τ⟩)^a = 4`). They
follow instead from `lam_sub_ge_delta_mul_jbr_rpow_sub`: `λ†`'s decrement dominates the decrement
of P01's *closed-form* profile `δ⟨·⟩^{-a}`, because the two are integrals of `a·δ·⟨r⟩^{-1-a}` and
`a·δ·r·⟨r⟩^{-a-2}` and `r/⟨r⟩ ≤ 1` on `[0,∞)`. So every bound P01's profile satisfied, `λ†`
satisfies too — which is the single-case argument `rem:P09-timegap` says it did not find. -/

/-- **FTC representation of the decrement.** `λ(τ) − λ(t) = a·δ·∫_τ^t ⟨r⟩^{-1-a} dr`, at every
pair of reals. -/
theorem lam_sub_eq_intervalIntegral {d : ℕ} (P : LDParameters d) (τ t : ℝ) :
    lam P τ - lam P t = P.a * P.delta * ∫ r in τ..t, jbr r ^ (-1 - P.a) := by
  have hglob : Integrable (fun u : ℝ => jbr u ^ (-1 - P.a)) := integrable_jbr_rpow_radius P
  have hFTC : ∫ r in τ..t, -(P.a * P.delta * jbr r ^ (-1 - P.a)) = lam P t - lam P τ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_lam P r)
      (hglob.const_mul (P.a * P.delta)).neg.intervalIntegrable
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hFTC
  linarith

/-- **`eq:P09-gap` — the ungated time gap.** For `0 ≤ τ ≤ t`,

`λ(τ) − λ(t) ≥ a·δ·(t − τ)·⟨t⟩^{-1-a}`,

by monotonicity of the integrand alone: on `[τ,t]` we have `⟨r⟩ ≤ ⟨t⟩` and the exponent is
negative, so `⟨r⟩^{-1-a} ≥ ⟨t⟩^{-1-a}`, and the integral of the constant is `(t − τ)⟨t⟩^{-1-a}`.

**No `1 ≤ t` gate**, unlike P03's `lam_sub_ge_timegap_quarter`: this is the second thing
`DEC-10` buys, and it resolves the human issue `A-timegap-small-t-gating` in the favourable
direction. -/
theorem lam_sub_ge_timegap {d : ℕ} (P : LDParameters d) {t τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    lam P τ - lam P t ≥ P.a * P.delta * (t - τ) * jbr t ^ (-1 - P.a) := by
  have hcont : Continuous (fun u : ℝ => jbr u ^ (-1 - P.a)) := continuous_lam_integrand P
  have hmono : (∫ _r in τ..t, jbr t ^ (-1 - P.a)) ≤ ∫ r in τ..t, jbr r ^ (-1 - P.a) := by
    refine intervalIntegral.integral_mono_on hτt
      (intervalIntegrable_const) (hcont.intervalIntegrable τ t) ?_
    intro x hx
    simp only [Set.mem_Icc] at hx
    obtain ⟨hxτ, hxt⟩ := hx
    have hx0 : 0 ≤ x := le_trans hτ0 hxτ
    have hbrx : jbr x ≤ jbr t := by
      rw [jbr_real x, jbr_real t]; exact Real.sqrt_le_sqrt (by nlinarith)
    exact Real.rpow_le_rpow_of_nonpos (jbr_pos x) hbrx (by linarith [P.ha_lo])
  have hconst : (∫ _r in τ..t, jbr t ^ (-1 - P.a)) = (t - τ) * jbr t ^ (-1 - P.a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [ge_iff_le, lam_sub_eq_intervalIntegral]
  have hcoef : 0 ≤ P.a * P.delta := mul_nonneg P.ha_lo.le P.hdelta.le
  calc P.a * P.delta * (t - τ) * jbr t ^ (-1 - P.a)
      = P.a * P.delta * ((t - τ) * jbr t ^ (-1 - P.a)) := by ring
    _ = P.a * P.delta * ∫ _r in τ..t, jbr t ^ (-1 - P.a) := by rw [hconst]
    _ ≤ P.a * P.delta * ∫ r in τ..t, jbr r ^ (-1 - P.a) :=
        mul_le_mul_of_nonneg_left hmono hcoef

/-- **The comparison that keeps P03's landed shapes alive.** For `0 ≤ τ ≤ t`,

`λ†(τ) − λ†(t) ≥ δ·(⟨τ⟩^{-a} − ⟨t⟩^{-a})`,

i.e. the derivative-first radius' decrement dominates the decrement of P01's closed-form profile.
Both sides are interval integrals — of `a·δ·⟨r⟩^{-1-a}` and of `δ·a·r·⟨r⟩^{-a-2}` respectively —
and on `[τ,t] ⊆ [0,∞)` the second integrand is the first times `r/⟨r⟩ ≤ 1` (`norm_le_jbr` at
`r ≥ 0`). Every bound P01's profile satisfied therefore survives the redefinition verbatim. -/
theorem lam_sub_ge_delta_mul_jbr_rpow_sub {d : ℕ} (P : LDParameters d) {t τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    lam P τ - lam P t ≥ P.delta * (jbr τ ^ (-P.a) - jbr t ^ (-P.a)) := by
  have hcont : Continuous (fun u : ℝ => jbr u ^ (-1 - P.a)) := continuous_lam_integrand P
  have hcontg : Continuous (fun r : ℝ => P.a * r * jbr r ^ (-P.a - 2)) :=
    continuous_jbr_rpow_mul P.a
  -- pointwise: `a·r·⟨r⟩^{-a-2} ≤ a·⟨r⟩^{-1-a}` for `r ≥ 0`
  have hptwise : ∀ r : ℝ, 0 ≤ r →
      P.a * r * jbr r ^ (-P.a - 2) ≤ P.a * jbr r ^ (-1 - P.a) := by
    intro r hr
    have hjpos : 0 < jbr r := jbr_pos r
    have hsplit : jbr r ^ (-P.a - 2) = jbr r ^ (-1 - P.a) * (jbr r)⁻¹ := by
      rw [show (jbr r)⁻¹ = jbr r ^ (-1 : ℝ) from (Real.rpow_neg_one (jbr r)).symm,
        ← Real.rpow_add hjpos]
      congr 1
      ring
    have hrle : r ≤ jbr r :=
      le_trans (le_abs_self r) (by rw [← Real.norm_eq_abs]; exact norm_le_jbr r)
    have hratio : r * (jbr r)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hjpos).mpr hrle
    have hcoef : 0 ≤ P.a * jbr r ^ (-1 - P.a) :=
      mul_nonneg P.ha_lo.le (Real.rpow_pos_of_pos hjpos _).le
    calc P.a * r * jbr r ^ (-P.a - 2)
        = (P.a * jbr r ^ (-1 - P.a)) * (r * (jbr r)⁻¹) := by rw [hsplit]; ring
      _ ≤ (P.a * jbr r ^ (-1 - P.a)) * 1 := mul_le_mul_of_nonneg_left hratio hcoef
      _ = P.a * jbr r ^ (-1 - P.a) := by ring
  have hmono : (∫ r in τ..t, P.a * r * jbr r ^ (-P.a - 2))
      ≤ ∫ r in τ..t, P.a * jbr r ^ (-1 - P.a) := by
    refine intervalIntegral.integral_mono_on hτt (hcontg.intervalIntegrable τ t)
      ((hcont.const_mul P.a).intervalIntegrable τ t) ?_
    intro x hx
    simp only [Set.mem_Icc] at hx
    exact hptwise x (le_trans hτ0 hx.1)
  rw [ge_iff_le, lam_sub_eq_intervalIntegral, jbr_rpow_neg_sub_eq_intervalIntegral]
  calc P.delta * ∫ r in τ..t, P.a * r * jbr r ^ (-P.a - 2)
      ≤ P.delta * ∫ r in τ..t, P.a * jbr r ^ (-1 - P.a) :=
        mul_le_mul_of_nonneg_left hmono P.hdelta.le
    _ = P.a * P.delta * ∫ r in τ..t, jbr r ^ (-1 - P.a) := by
        rw [intervalIntegral.integral_const_mul]; ring

/-- **`lem:A-timegap` (P03, packet `p03a-scalar-bracket-multiplier`), preserved verbatim.**
For `t ≥ 1` and `0 ≤ τ ≤ t`,

`λ(τ) − λ(t) ≥ (a·δ/4)·(t − τ)/(⟨τ⟩^a·⟨t⟩)`.

This is P03's landed shape, unchanged by the P09 Slice B redefinition of `lam`: it is
`lam_sub_ge_delta_mul_jbr_rpow_sub` composed with the scalar Bernoulli/Lipschitz-below engine
`jbr_rpow_neg_sub_ge_quarter`, which is the old proof's arithmetic with `lam` removed. The `t ≥ 1`
hypothesis is essential *for this shape*; the ungated `lam_sub_ge_timegap` needs no gate. -/
theorem lam_sub_ge_timegap_quarter {d : ℕ} (P : LDParameters d) {t τ : ℝ}
    (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    lam P τ - lam P t ≥ (P.a * P.delta / 4) * (t - τ) / (jbr τ ^ P.a * jbr t) := by
  have hcore := jbr_rpow_neg_sub_ge_quarter P.ha_lo P.ha_hi.le ht hτ0 hτt
  have hbridge := lam_sub_ge_delta_mul_jbr_rpow_sub P hτ0 hτt
  have heq : (P.a * P.delta / 4) * (t - τ) / (jbr τ ^ P.a * jbr t)
      = P.delta * ((P.a / 4) * (t - τ) / (jbr τ ^ P.a * jbr t)) := by ring
  rw [ge_iff_le, heq]
  exact le_trans (mul_le_mul_of_nonneg_left hcore P.hdelta.le) hbridge

set_option linter.unusedVariables false in
/-- **`rem:A-timegap-fallback` (P03), preserved verbatim.** For `0 ≤ τ ≤ t`,

`λ(τ) − λ(t) ≥ (δ·a/2)·(t² − τ²)/⟨t⟩^{a+2}`,

with no `t ≥ 1` gate. Same route as `lam_sub_ge_timegap_quarter`, through the scalar engine
`jbr_rpow_neg_sub_ge_fallback`. Kept because its two landed call sites
(`Echo/WindowIntegral.lean`, `Echo/Row.lean`) consume this exact shape. The `0 ≤ t` hypothesis is
the landed signature's and is kept so those two call sites need no edit. -/
theorem lam_sub_ge_timegap_fallback {d : ℕ} (P : LDParameters d) {t τ : ℝ}
    (ht : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    lam P τ - lam P t ≥ (P.delta * P.a / 2) * (t ^ 2 - τ ^ 2) / jbr t ^ (P.a + 2) := by
  have hcore := jbr_rpow_neg_sub_ge_fallback P.ha_lo hτ0 hτt
  have hbridge := lam_sub_ge_delta_mul_jbr_rpow_sub P hτ0 hτt
  have heq : (P.delta * P.a / 2) * (t ^ 2 - τ ^ 2) / jbr t ^ (P.a + 2)
      = P.delta * ((P.a / 2) * (t ^ 2 - τ ^ 2) / jbr t ^ (P.a + 2)) := by ring
  rw [ge_iff_le, heq]
  exact le_trans (mul_le_mul_of_nonneg_left hcore P.hdelta.le) hbridge

end LandauDamping
