/-
# Layer D.2 — the column supremum of the remainder kernel (`lem:P12-rem-col`)

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`), `sec:P12-remainder` D.2, item 23.

**This is not the row bound transposed.**  `sec:P12-machine`(5) records what happened when a sibling
packet checked one direction and asserted the other; the two directions genuinely differ.  The row's
`τ`-integral is closed by the **drift window**; the column's `t`-integral is closed by the drift
window only on the near range `t ≤ max(2τ,1)`, and on the far range `t ≥ max(2τ,1)` it is closed by
the **gain**, whose exponent has to be split in half (`eq:P12-colgain`) — one half surviving for the
`t`-integral, the other extracted as `e^{−c₄|k|^sτ^{s−a}}`.

## The three `t`-ranges, and why there are two here

The source covers `[τ,∞)` by `[τ,2τ]`, `[2τ,∞)∩[0,1]` and `[max(2τ,1),∞)`.  The first two are both
closed by the `dt` drift window `exists_driftWindowConst'` with the gain discarded and the time
weight bounded by `⟨t⟩ ≤ 2⟨τ⟩` — the source separates them only to write an explicit constant — so
they are merged here into the single near range `[0,max(2τ,1))`, on which `remPre_le_near` applies.
The far range is the source's (c) verbatim.

## The far range

`timegap_far` gives `Δ ≥ c₂⟨τ⟩^{-a}` and `⟨K⟩ ≥ t` (`le_mixedBracket_onLine`), so
`θ₀Δ⟨K⟩^s ≥ 2γ⟨τ⟩^{-a}t^s`.  Half of that survives as `e^{−γ⟨τ⟩^{-a}t^s}` and is integrated by

    ∫_0^∞ t^b e^{−γ⟨τ⟩^{-a}t^s} dt = ⟨τ⟩^{a(b+1)/s}·C₅            (`eq:P12-tint`)

— the exponent bookkeeping of `eq:P12-tint`, proved here as `integral_far_time` from the change of
variables `t ↦ ⟨τ⟩^{-a/s}·t` (`integral_Ioi_rpow_mul_exp_scale`).  The other half is the *far-time
extraction* `e^{−c₄τ^{s−a}}` of `eq:P12-colgain` (`colgain_extraction`, with the source's `τ ≥ 1`
and `τ < 1` sub-cases, the second using `τ^{s−a} ≤ 1`, i.e. `s > a`), and it is what makes
`⟨τ⟩^{a(b+1)/s}e^{−c₄τ^{s−a}}` bounded uniformly in `τ ≥ 0` (`exists_remTauBound`, the source's
`max{M₂,M₃}`).

The source keeps a factor `|k|^{-(b+1)}` through `eq:P12-tint` and then discards it by `|k| ≥ 1`;
here `|k|^s ≥ 1` is used at the start instead, so the `k`-dependence never enters the `t`-integral.
The `k`-sum is closed, as in the row, by the Gevrey lattice tail `e^{−β_*|k−ℓ|^s}` after the
reindexing `k ↦ k−ℓ`.

## Hypotheses

`has : P.a < P.s` only — `eq:P12-athreshold` is not used (`rem:P12-rem-ledger`).  `hd : 0 < d` is
the drift window's.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Reaction.Remainder.Split

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## `eq:P12-tint` — the far-time integral and its `⟨τ⟩`-scaling -/

/-- **The scaling law behind `eq:P12-tint`.**  For `K > 0`,

`∫_0^∞ t^b e^{−γK^s t^s} dt = K^{−(b+1)}·∫_0^∞ u^b e^{−γu^s} du`,

by the change of variables `u = Kt` (`integral_comp_mul_left_Ioi`): one power of `K^{-1}` from
`du = K dt` and `K^{-b}` from `u^b = K^b t^b`.  Stated as an identity, with no integrability
hypothesis — both sides are the Bochner integral of the same function up to the substitution. -/
theorem integral_Ioi_rpow_mul_exp_scale {b s gamma K : ℝ} (hK : 0 < K) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ b * Real.exp (-(gamma * K ^ s) * t ^ s))
      = K ^ (-(b + 1)) * ∫ u in Set.Ioi (0 : ℝ), u ^ b * Real.exp (-gamma * u ^ s) := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ b * Real.exp (-gamma * u ^ s)) 0 hK
  simp only [mul_zero, smul_eq_mul] at hcomp
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_), integral_const_mul] at hcomp
  · have hKb : (0 : ℝ) < K ^ b := Real.rpow_pos_of_pos hK _
    have hkk : K ^ (-(b + 1)) = (K ^ b)⁻¹ * K⁻¹ := by
      rw [show -(b + 1) = -b + -1 from by ring, Real.rpow_add hK, Real.rpow_neg hK.le b,
        Real.rpow_neg hK.le 1, Real.rpow_one]
    rw [hkk, mul_assoc, ← hcomp, ← mul_assoc, inv_mul_cancel₀ hKb.ne', one_mul]
  · have ht0 : (0 : ℝ) < t := ht
    rw [Real.mul_rpow hK.le ht0.le, Real.mul_rpow hK.le ht0.le,
      show -gamma * (K ^ s * t ^ s) = -(gamma * K ^ s) * t ^ s from by ring]
    ring

/-- **`C₅` of `eq:P12-remconst2`** — the normalized far-time integral
`∫_0^∞ u^b e^{−γu^s} du`, finite by `lem:P12-exp-poly`(ii)
(`Echo.integrableOn_Ioi_rpow_mul_exp_neg_rpow` at `σ = b > −1`).  The source's closed form
`s^{-1}Γ((b+1)/s)γ^{-(b+1)/s}` is not reproduced. -/
noncomputable def remTailConst (P : LDParameters d) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ P.b * Real.exp (-remGamma P * u ^ P.s)

theorem remTailConst_nonneg (P : LDParameters d) : 0 ≤ remTailConst P :=
  setIntegral_nonneg measurableSet_Ioi
    (fun _u hu => mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le)

/-- **`eq:P12-tint`.**  `∫_0^∞ t^b e^{−γ⟨τ⟩^{-a}t^s} dt = ⟨τ⟩^{a(b+1)/s}·C₅`.

`integral_Ioi_rpow_mul_exp_scale` at `K = ⟨τ⟩^{-a/s}`, for which `K^s = ⟨τ⟩^{-a}` and
`K^{-(b+1)} = ⟨τ⟩^{a(b+1)/s}`.  This is the exponent bookkeeping the source verifies symbolically
in `sec:P12-machine`(1). -/
theorem integral_far_time (P : LDParameters d) (tau : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s))
      = jbr tau ^ (P.a * (P.b + 1) / P.s) * remTailConst P := by
  have hs : (0 : ℝ) < P.s := s_pos P
  have hsne : P.s ≠ 0 := hs.ne'
  have hj : (0 : ℝ) < jbr tau := jbr_pos tau
  have hK : (0 : ℝ) < jbr tau ^ (-P.a / P.s) := Real.rpow_pos_of_pos hj _
  have hKs : (jbr tau ^ (-P.a / P.s)) ^ P.s = jbr tau ^ (-P.a) := by
    rw [← Real.rpow_mul hj.le]
    congr 1
    field_simp
  have hKb : (jbr tau ^ (-P.a / P.s)) ^ (-(P.b + 1)) = jbr tau ^ (P.a * (P.b + 1) / P.s) := by
    rw [← Real.rpow_mul hj.le]
    congr 1
    field_simp
  rw [← hKs, integral_Ioi_rpow_mul_exp_scale hK, hKb, remTailConst]

/-! ## `eq:P12-colgain` — the far-time extraction -/

/-- **The far-time extraction of `eq:P12-colgain`.**  For `t ≥ 1` and `0 ≤ 2τ ≤ t`,

`c₄·τ^{s−a} ≤ γ·⟨τ⟩^{-a}·t^s`,   `c₄ = γ2^{-a/2}`.

This is the one place `t ≥ 2τ` is used, and it splits into the source's two sub-cases:

* `τ ≥ 1`: `⟨τ⟩ ≤ √2τ` gives `⟨τ⟩^{-a} ≥ 2^{-a/2}τ^{-a}`, and `t ≥ 2τ ≥ τ` gives `t^s ≥ τ^s`;
* `0 ≤ τ < 1`: `⟨τ⟩ ≤ √2` gives `⟨τ⟩^{-a} ≥ 2^{-a/2}`, `t ≥ 1` gives `t^s ≥ 1`, and `τ^{s−a} ≤ 1`
  — **this is where `s > a` is used**, and it is one of only three places in Layer D. -/
theorem colgain_extraction (P : LDParameters d) (has : P.a < P.s) {t tau : ℝ} (ht : 1 ≤ t)
    (h0 : 0 ≤ tau) (h2 : 2 * tau ≤ t) :
    remC4 P * tau ^ (P.s - P.a) ≤ remGamma P * jbr tau ^ (-P.a) * t ^ P.s := by
  have hga : 0 < remGamma P := remGamma_pos P
  have hjtau : 0 < jbr tau := jbr_pos tau
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpow2 : Real.sqrt 2 ^ (-P.a) = (2 : ℝ) ^ (-P.a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rcases le_or_gt 1 tau with h1 | h1
  · -- `τ ≥ 1`.
    have htaupos : (0 : ℝ) < tau := by linarith
    have hjb : jbr tau ≤ Real.sqrt 2 * tau := Echo.jbr_le_sqrt_two_mul h1
    have hA : (0 : ℝ) < Real.sqrt 2 * tau := by positivity
    have hstep1 : (Real.sqrt 2 * tau) ^ (-P.a) ≤ jbr tau ^ (-P.a) := by
      have hb1 : (0 : ℝ) < jbr tau ^ P.a := Real.rpow_pos_of_pos hjtau _
      have hb2 : (0 : ℝ) < (Real.sqrt 2 * tau) ^ P.a := Real.rpow_pos_of_pos hA _
      rw [Real.rpow_neg hA.le, Real.rpow_neg hjtau.le, inv_le_inv₀ hb2 hb1]
      exact Real.rpow_le_rpow hjtau.le hjb P.ha_lo.le
    have hsplit : (Real.sqrt 2 * tau) ^ (-P.a) = (2 : ℝ) ^ (-P.a / 2) * tau ^ (-P.a) := by
      rw [Real.mul_rpow hsq2.le htaupos.le, hpow2]
    have hts : tau ^ P.s ≤ t ^ P.s :=
      Real.rpow_le_rpow htaupos.le (by linarith) (s_pos P).le
    have hexp : tau ^ (-P.a) * tau ^ P.s = tau ^ (P.s - P.a) := by
      rw [← Real.rpow_add htaupos]
      congr 1
      ring
    calc remC4 P * tau ^ (P.s - P.a)
        = remGamma P * ((2 : ℝ) ^ (-P.a / 2) * tau ^ (-P.a) * tau ^ P.s) := by
          rw [remC4, ← hexp]; ring
      _ ≤ remGamma P * (jbr tau ^ (-P.a) * t ^ P.s) := by
          refine mul_le_mul_of_nonneg_left ?_ hga.le
          calc (2 : ℝ) ^ (-P.a / 2) * tau ^ (-P.a) * tau ^ P.s
              = (Real.sqrt 2 * tau) ^ (-P.a) * tau ^ P.s := by rw [hsplit]
            _ ≤ jbr tau ^ (-P.a) * tau ^ P.s :=
                mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg htaupos.le _)
            _ ≤ jbr tau ^ (-P.a) * t ^ P.s :=
                mul_le_mul_of_nonneg_left hts (Real.rpow_nonneg hjtau.le _)
      _ = remGamma P * jbr tau ^ (-P.a) * t ^ P.s := by ring
  · -- `0 ≤ τ < 1`.
    have hjb : jbr tau ≤ Real.sqrt 2 := jbr_le_sqrt_two h0 h1.le
    have hstep1 : (2 : ℝ) ^ (-P.a / 2) ≤ jbr tau ^ (-P.a) := by
      rw [← hpow2]
      have hb1 : (0 : ℝ) < jbr tau ^ P.a := Real.rpow_pos_of_pos hjtau _
      have hb2 : (0 : ℝ) < Real.sqrt 2 ^ P.a := Real.rpow_pos_of_pos hsq2 _
      rw [Real.rpow_neg hsq2.le, Real.rpow_neg hjtau.le, inv_le_inv₀ hb2 hb1]
      exact Real.rpow_le_rpow hjtau.le hjb P.ha_lo.le
    have hts : (1 : ℝ) ≤ t ^ P.s := by
      calc (1 : ℝ) = (1 : ℝ) ^ P.s := (Real.one_rpow _).symm
        _ ≤ t ^ P.s := Real.rpow_le_rpow zero_le_one ht (s_pos P).le
    have htaule : tau ^ (P.s - P.a) ≤ 1 := Real.rpow_le_one h0 h1.le (by linarith)
    calc remC4 P * tau ^ (P.s - P.a)
        ≤ remC4 P * 1 := mul_le_mul_of_nonneg_left htaule (remC4_pos P).le
      _ = remGamma P * (2 : ℝ) ^ (-P.a / 2) := by rw [remC4]; ring
      _ ≤ remGamma P * (jbr tau ^ (-P.a) * t ^ P.s) := by
          refine mul_le_mul_of_nonneg_left ?_ hga.le
          calc (2 : ℝ) ^ (-P.a / 2) = (2 : ℝ) ^ (-P.a / 2) * 1 := (mul_one _).symm
            _ ≤ jbr tau ^ (-P.a) * t ^ P.s :=
                mul_le_mul hstep1 hts zero_le_one (Real.rpow_nonneg hjtau.le _)
      _ = remGamma P * jbr tau ^ (-P.a) * t ^ P.s := by ring

/-- **`eq:P12-colgain`, assembled.**  On the far range `t ≥ max(2τ,1)`,

`remPre(t,τ,k) ≤ √2^b·e^{−c₄τ^{s−a}}·(t^b·e^{−γ⟨τ⟩^{-a}t^s})`.

The time weight is `⟨t⟩^b ≤ (√2 t)^b` (`t ≥ 1`) with `⟨τ⟩^{-b} ≤ 1`; the gain uses
`Δ ≥ c₂⟨τ⟩^{-a}` (`timegap_far`) and `⟨K⟩ ≥ t` (`le_mixedBracket_onLine`), giving
`θ₀Δ⟨K⟩^s ≥ 2γ⟨τ⟩^{-a}t^s`, half of which is kept for the `t`-integral and half spent on
`colgain_extraction`. -/
theorem remPre_le_far (P : LDParameters d) (has : P.a < P.s) {t tau : ℝ} (ht : 1 ≤ t)
    (h0 : 0 ≤ tau) (h2 : 2 * tau ≤ t) (k : SchurTest.Lat d) :
    remPre P t tau k
      ≤ Real.sqrt 2 ^ P.b * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
        * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s)) := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hratio : jbr t ^ P.b / jbr tau ^ P.b ≤ Real.sqrt 2 ^ P.b * t ^ P.b := by
    refine le_trans (div_le_self (Real.rpow_nonneg (jbr_pos t).le _) (one_le_jbr_rpow_b P tau)) ?_
    calc jbr t ^ P.b ≤ (Real.sqrt 2 * t) ^ P.b :=
          Real.rpow_le_rpow (jbr_pos t).le (Echo.jbr_le_sqrt_two_mul ht) hb0
      _ = Real.sqrt 2 ^ P.b * t ^ P.b := Real.mul_rpow hsq2.le ht0
  have hKt : t ≤ mixedBracket k.val (Echo.modeVel t k) := by
    simpa only [Echo.modeVel] using le_mixedBracket_onLine k.property t
  have hKs : t ^ P.s ≤ mixedBracket k.val (Echo.modeVel t k) ^ P.s :=
    Real.rpow_le_rpow ht0 hKt (s_pos P).le
  have hmul : remC2 P * jbr tau ^ (-P.a) * t ^ P.s
      ≤ (lam P tau - lam P t) * mixedBracket k.val (Echo.modeVel t k) ^ P.s :=
    mul_le_mul (timegap_far P ht h0 h2) hKs (Real.rpow_nonneg ht0 _)
      (gain_nonneg P h0 (by linarith))
  have hgainbd : Real.exp (-(thetazero P.s * (lam P tau - lam P t))
        * mixedBracket k.val (Echo.modeVel t k) ^ P.s)
      ≤ Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
        * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcg := colgain_extraction P has ht h0 h2
    have hscaled := mul_le_mul_of_nonneg_left hmul (thetazero_pos P.s).le
    have hgamma : remGamma P = thetazero P.s * remC2 P / 2 := rfl
    rw [hgamma] at hcg ⊢
    linarith
  rw [remPre]
  refine le_trans (mul_le_mul hratio hgainbd (Real.exp_pos _).le
    (mul_nonneg (Real.rpow_nonneg hsq2.le _) (Real.rpow_nonneg ht0 _))) (le_of_eq ?_)
  ring

/-- **`max{M₂,M₃}` of `eq:P12-remconst2`.**  `⟨τ⟩^{a(b+1)/s}·e^{−c₄τ^{s−a}}` is bounded uniformly
over `τ ≥ 0`: for `τ ≥ 1` by `Echo.pow_mul_exp_neg_rpow_bounded` after `⟨τ⟩ ≤ √2τ` (the source's
`M₂`), and for `0 ≤ τ < 1` by `⟨τ⟩ ≤ √2` with the exponential `≤ 1` (the source's `M₃`).  This is
the second of the three uses of `s > a` in Layer D. -/
theorem exists_remTauBound (P : LDParameters d) (has : P.a < P.s) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ tau : ℝ, 0 ≤ tau →
      jbr tau ^ (P.a * (P.b + 1) / P.s) * Real.exp (-(remC4 P) * tau ^ (P.s - P.a)) ≤ E := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have hQ : (0 : ℝ) ≤ P.a * (P.b + 1) / P.s := by
    have h1 : (0 : ℝ) < P.a := P.ha_lo
    have h2 : (0 : ℝ) < P.s := s_pos P
    positivity
  obtain ⟨C, hC0, hC⟩ := Echo.pow_mul_exp_neg_rpow_bounded hQ
    (show (0 : ℝ) < P.s - P.a by linarith) (remC4_pos P)
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hroot : (0 : ℝ) ≤ Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) := Real.rpow_nonneg hsq2.le _
  refine ⟨Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * max C 1,
    mul_nonneg hroot (le_trans zero_le_one (le_max_right _ _)), ?_⟩
  intro tau h0
  have hjtau : (0 : ℝ) < jbr tau := jbr_pos tau
  have hexpnn : (0 : ℝ) < Real.exp (-(remC4 P) * tau ^ (P.s - P.a)) := Real.exp_pos _
  rcases le_or_gt 1 tau with h1 | h1
  · -- `τ ≥ 1`: the source's `M₂`.
    have htaupos : (0 : ℝ) < tau := by linarith
    have hjb : jbr tau ^ (P.a * (P.b + 1) / P.s)
        ≤ Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * tau ^ (P.a * (P.b + 1) / P.s) := by
      calc jbr tau ^ (P.a * (P.b + 1) / P.s) ≤ (Real.sqrt 2 * tau) ^ (P.a * (P.b + 1) / P.s) :=
            Real.rpow_le_rpow hjtau.le (Echo.jbr_le_sqrt_two_mul h1) hQ
        _ = Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * tau ^ (P.a * (P.b + 1) / P.s) :=
            Real.mul_rpow hsq2.le htaupos.le
    calc jbr tau ^ (P.a * (P.b + 1) / P.s) * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
        ≤ (Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * tau ^ (P.a * (P.b + 1) / P.s))
            * Real.exp (-(remC4 P) * tau ^ (P.s - P.a)) :=
          mul_le_mul_of_nonneg_right hjb hexpnn.le
      _ = Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s)
            * (tau ^ (P.a * (P.b + 1) / P.s) * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))) := by
          ring
      _ ≤ Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * max C 1 :=
          mul_le_mul_of_nonneg_left (le_trans (hC tau h1) (le_max_left _ _)) hroot
  · -- `0 ≤ τ < 1`: the source's `M₃`.
    have hjb : jbr tau ^ (P.a * (P.b + 1) / P.s)
        ≤ Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) :=
      Real.rpow_le_rpow hjtau.le (jbr_le_sqrt_two h0 h1.le) hQ
    have hexp1 : Real.exp (-(remC4 P) * tau ^ (P.s - P.a)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have h4 : (0 : ℝ) ≤ tau ^ (P.s - P.a) := Real.rpow_nonneg h0 _
      nlinarith [(remC4_pos P).le]
    calc jbr tau ^ (P.a * (P.b + 1) / P.s) * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
        ≤ Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * 1 :=
          mul_le_mul hjb hexp1 hexpnn.le hroot
      _ = Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) := mul_one _
      _ ≤ Real.sqrt 2 ^ (P.a * (P.b + 1) / P.s) * max C 1 := by
          have h5 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
          nlinarith

/-! ## Item 23 — `lem:P12-rem-col` -/

/-- **`lem:P12-rem-col` (`eq:P12-rem-col`) — P12 item 23.**  A single constant `B ≥ 0` bounds the
Schur column mass of the remainder kernel uniformly in *every* real time `τ` and every mode
`ℓ ≠ 0`:

`∑_{k≠0} ∫_{[0,∞)} Rem(t,τ,k,ℓ) dt ≤ B`.

**Proof.**  At `τ < 0` the mass is `0`, because `RemK` carries the `0 ≤ τ` guard in its own
definition (decision D1-A applied to the remainder; `Echo.SchC` repairs the reaction kernel the
same way after the fact).  At `τ ≥ 0` the domain splits at `T₀ = max(2τ,1)`:

* **near**, `t ∈ [0,T₀)`: `remPre ≤ 2^b` (`remPre_le_near`), and the drift factor is integrated
  over all of `ℝ` in `dt` by `CylinderFourier.exists_driftWindowConst'` (the `k ≠ 0` form), giving
  `W_*/|k|`; `1/|ℓ|·W_*/|k| ≤ W_*` by `|k|,|ℓ| ≥ 1`.  This is the source's (a) and (b) together;
* **far**, `t ∈ [T₀,∞)`: the drift is discarded (`≤ 1`) and the gain is split
  (`remPre_le_far`, `eq:P12-colgain`); the surviving half is integrated by `eq:P12-tint`
  (`integral_far_time`) and the extracted half bounds `⟨τ⟩^{a(b+1)/s}` uniformly
  (`exists_remTauBound`).  This is the source's (c).

Both parts leave the Gevrey lattice tail `e^{−β_*|k−ℓ|^s}`, summed over `k` by
`tsum_exp_neg_latticeNorm_comp_le` after the reindexing `k ↦ k−ℓ`.

The constant is existential: the source's
`B_R = S₁(2^bW_* + 2^{b/2} + 2^{b/2}C₅max{M₂,M₃})` of `eq:P12-rem-col` is not computed. -/
theorem exists_colBound_RemK (P : LDParameters d) (hd : 0 < d) (has : P.a < P.s) :
    ∃ B : ℝ, 0 ≤ B ∧ SchurTest.ColBound (RemK P P.s (cstar P.s) (thetazero P.s)) B := by
  obtain ⟨W, hW0, hW⟩ :=
    CylinderFourier.exists_driftWindowConst' (d := d) hd (betastar_pos P) (s_pos P)
  obtain ⟨E, hE0, hE⟩ := exists_remTauBound P has
  have hS0 : (0 : ℝ) ≤ Echo.echoLatConstD (d := d) (betastar P) P.s :=
    Echo.echoLatConstD_nonneg _ _
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have hCnear : (0 : ℝ) ≤ (2 : ℝ) ^ P.b * W :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hW0
  have hCfar : (0 : ℝ) ≤ Real.sqrt 2 ^ P.b * remTailConst P * E :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2.le _) (remTailConst_nonneg P)) hE0
  -- The `dt` drift window, restated in the `Echo.modeVel` spelling the kernel uses.
  have hwin : ∀ (tau : ℝ) (k l : SchurTest.Lat d),
      (∫⁻ t : ℝ, ENNReal.ofReal
          (Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)))
        ≤ ENNReal.ofReal (W / latticeNorm k.val) := by
    intro tau k l
    simpa only [Echo.modeVel] using hW k.val l.val k.property tau
  refine ⟨((2 : ℝ) ^ P.b * W + Real.sqrt 2 ^ P.b * remTailConst P * E)
    * Echo.echoLatConstD (d := d) (betastar P) P.s,
    mul_nonneg (by linarith) hS0, ?_⟩
  intro tau l
  rcases le_or_gt 0 tau with h0 | h0
  swap
  · -- `τ < 0`: the `0 ≤ τ` guard of `eq:P12-Rem` kills the kernel outright.
    have hfib : ∀ k : SchurTest.Lat d,
        (∫⁻ t in Set.Ici (0 : ℝ),
          SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l) = 0 := by
      intro k
      refine setLIntegral_eq_zero measurableSet_Ici (fun t _ => ?_)
      exact kernelE_RemK_eq_zero P (fun h => absurd h.1 (not_le.mpr h0)) k l
    have hzero : SchurTest.colSum (RemK P P.s (cstar P.s) (thetazero P.s)) tau l = 0 := by
      rw [SchurTest.colSum]
      simp only [hfib, tsum_zero]
    rw [hzero]
    exact zero_le
  · -- `0 ≤ τ`.
    have hn1 : (1 : ℝ) ≤ latticeNorm l.val := one_le_latticeNorm l.property
    have hnpos : (0 : ℝ) < latticeNorm l.val := by linarith
    have hi0 : (0 : ℝ) ≤ (latticeNorm l.val)⁻¹ := inv_nonneg.mpr hnpos.le
    have hninv : (latticeNorm l.val)⁻¹ ≤ 1 := by
      have h := (div_le_one hnpos).mpr hn1
      rwa [one_div] at h
    have hT0 : (1 : ℝ) ≤ max (2 * tau) 1 := le_max_right _ _
    have hsplit : Set.Ici (0 : ℝ) = Set.Ico 0 (max (2 * tau) 1) ∪ Set.Ici (max (2 * tau) 1) :=
      (Set.Ico_union_Ici_eq_Ici (by linarith)).symm
    -- ### The near range `[0, T₀)`
    have hnear : ∀ k : SchurTest.Lat d,
        (∫⁻ t in Set.Ico (0 : ℝ) (max (2 * tau) 1),
            SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ P.b * W
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
      intro k
      have hk1 : (1 : ℝ) ≤ latticeNorm k.val := one_le_latticeNorm k.property
      have hkpos : (0 : ℝ) < latticeNorm k.val := by linarith
      have hCl0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
          * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hi0) (Real.exp_pos _).le
      have hpt : ∀ t ∈ Set.Ico (0 : ℝ) (max (2 * tau) 1),
          SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l
            ≤ ENNReal.ofReal ((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ENNReal.ofReal (Real.exp
                  (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) := by
        intro t ht
        change ENNReal.ofReal (RemK P P.s (cstar P.s) (thetazero P.s) t tau k l) ≤ _
        rw [← ENNReal.ofReal_mul hCl0]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt tau t with hlet | hgt
        · have hor : t ≤ 1 ∨ t ≤ 2 * tau := by
            rcases lt_max_iff.mp ht.2 with h | h
            · exact Or.inr h.le
            · exact Or.inl h.le
          have h1 := RemK_le_remPre_mul P h0 hlet k l
          have h2 := remPre_le_near P h0 hlet hor k
          have hnn : (0 : ℝ) ≤ (latticeNorm l.val)⁻¹
              * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)
                * Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            mul_nonneg hi0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          refine le_trans (le_trans h1 (mul_le_mul_of_nonneg_right h2 hnn)) (le_of_eq ?_)
          ring
        · rw [RemK, if_neg (fun h => absurd h.2 (not_le.mpr hgt))]
          exact mul_nonneg hCl0 (Real.exp_pos _).le
      calc (∫⁻ t in Set.Ico (0 : ℝ) (max (2 * tau) 1),
              SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ∫⁻ t in Set.Ico (0 : ℝ) (max (2 * tau) 1),
              ENNReal.ofReal ((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                  * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                * ENNReal.ofReal (Real.exp
                    (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).mpr
              (Filter.Eventually.of_forall hpt))
        _ = ENNReal.ofReal ((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ∫⁻ t in Set.Ico (0 : ℝ) (max (2 * tau) 1), ENNReal.ofReal (Real.exp
                  (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp
                  (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ENNReal.ofReal (W / latticeNorm k.val) :=
            mul_le_mul' le_rfl (hwin tau k l)
        _ = ENNReal.ofReal (((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * (W / latticeNorm k.val)) := (ENNReal.ofReal_mul hCl0).symm
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ P.b * W
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hki : (latticeNorm k.val)⁻¹ ≤ 1 := by
              have h := (div_le_one hkpos).mpr hk1
              rwa [one_div] at h
            have hki0 : (0 : ℝ) ≤ (latticeNorm k.val)⁻¹ := inv_nonneg.mpr hkpos.le
            have hkey : (latticeNorm l.val)⁻¹ * (W / latticeNorm k.val) ≤ W := by
              rw [div_eq_mul_inv]
              calc (latticeNorm l.val)⁻¹ * (W * (latticeNorm k.val)⁻¹)
                  ≤ 1 * (W * (latticeNorm k.val)⁻¹) :=
                    mul_le_mul_of_nonneg_right hninv (mul_nonneg hW0 hki0)
                _ = W * (latticeNorm k.val)⁻¹ := one_mul _
                _ ≤ W * 1 := mul_le_mul_of_nonneg_left hki hW0
                _ = W := mul_one W
            have hME : (0 : ℝ) ≤ (2 : ℝ) ^ P.b
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
              mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le
            calc ((2 : ℝ) ^ P.b * (latticeNorm l.val)⁻¹
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                  * (W / latticeNorm k.val)
                = ((2 : ℝ) ^ P.b
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                    * ((latticeNorm l.val)⁻¹ * (W / latticeNorm k.val)) := by ring
              _ ≤ ((2 : ℝ) ^ P.b
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) * W :=
                  mul_le_mul_of_nonneg_left hkey hME
              _ = (2 : ℝ) ^ P.b * W
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) := by ring
    -- ### The far range `[T₀, ∞)`
    have hfar : ∀ k : SchurTest.Lat d,
        (∫⁻ t in Set.Ici (max (2 * tau) 1),
            SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ENNReal.ofReal (Real.sqrt 2 ^ P.b * remTailConst P * E
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
      intro k
      have hmu : (0 : ℝ) < remGamma P * jbr tau ^ (-P.a) :=
        mul_pos (remGamma_pos P) (Real.rpow_pos_of_pos (jbr_pos tau) _)
      have hC0 : (0 : ℝ) ≤ Real.sqrt 2 ^ P.b
          * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
          * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2.le _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hint : IntegrableOn (fun t : ℝ => t ^ P.b
          * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s)) (Set.Ioi 0) :=
        Echo.integrableOn_Ioi_rpow_mul_exp_neg_rpow hmu (s_pos P)
          (show (-1 : ℝ) < P.b by linarith [P.hb])
      have hpt : ∀ t ∈ Set.Ici (max (2 * tau) 1),
          SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l
            ≤ ENNReal.ofReal ((Real.sqrt 2 ^ P.b
                * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s))) := by
        intro t ht
        have htm : max (2 * tau) 1 ≤ t := ht
        have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_right _ _) htm
        have ht2 : 2 * tau ≤ t := le_trans (le_max_left _ _) htm
        change ENNReal.ofReal (RemK P P.s (cstar P.s) (thetazero P.s) t tau k l) ≤ _
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := RemK_le_remPre_mul P h0 (by linarith) k l
        have h2 := remPre_le_far P has ht1 h0 ht2 k
        have hdrop : (latticeNorm l.val)⁻¹
            * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)
              * Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s))
            ≤ Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) := by
          have hf1 : Real.exp (-(betastar P)
              * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have hnn : (0 : ℝ) ≤ ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s :=
              Real.rpow_nonneg (norm_nonneg _) _
            nlinarith [(betastar_pos P).le]
          have hE1 : (0 : ℝ) < Real.exp (-(betastar P)
              * latticeNorm (k.val - l.val) ^ P.s) := Real.exp_pos _
          calc (latticeNorm l.val)⁻¹
                * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)
                  * Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s))
              ≤ 1 * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) * 1) := by
                refine mul_le_mul hninv ?_ (by positivity) zero_le_one
                exact mul_le_mul_of_nonneg_left hf1 hE1.le
            _ = Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) := by ring
        have hrem0 : (0 : ℝ) ≤ remPre P t tau k := remPre_nonneg P t tau k
        have hfarnn : (0 : ℝ) ≤ Real.sqrt 2 ^ P.b
            * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
            * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s)) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2.le _) (Real.exp_pos _).le)
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
        calc RemK P P.s (cstar P.s) (thetazero P.s) t tau k l
            ≤ remPre P t tau k
              * ((latticeNorm l.val)⁻¹
                * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)
                  * Real.exp (-(betastar P)
                      * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s))) := h1
          _ ≤ remPre P t tau k
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
              mul_le_mul_of_nonneg_left hdrop hrem0
          _ ≤ (Real.sqrt 2 ^ P.b * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
                * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s)))
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (Real.sqrt 2 ^ P.b * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s)) := by ring
      have hsub : Set.Ici (max (2 * tau) 1) ⊆ Set.Ioi (0 : ℝ) := fun t ht =>
        lt_of_lt_of_le (by linarith : (0 : ℝ) < 1) (le_trans (le_max_right _ _) ht)
      have hval : ENNReal.ofReal ((Real.sqrt 2 ^ P.b
            * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
            * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
          * (jbr tau ^ (P.a * (P.b + 1) / P.s) * remTailConst P))
          = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt 2 ^ P.b
              * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
            * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s))) := by
        rw [← integral_far_time P tau, ← integral_const_mul]
        refine MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
        intro t ht
        exact mul_nonneg hC0 (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
      calc (∫⁻ t in Set.Ici (max (2 * tau) 1),
              SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ∫⁻ t in Set.Ici (max (2 * tau) 1), ENNReal.ofReal ((Real.sqrt 2 ^ P.b
              * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
            * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s))) :=
            lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ici).mpr
              (Filter.Eventually.of_forall hpt))
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt 2 ^ P.b
              * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
            * (t ^ P.b * Real.exp (-(remGamma P * jbr tau ^ (-P.a)) * t ^ P.s))) :=
            lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
        _ = ENNReal.ofReal ((Real.sqrt 2 ^ P.b
              * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
            * (jbr tau ^ (P.a * (P.b + 1) / P.s) * remTailConst P)) := hval.symm
        _ ≤ ENNReal.ofReal (Real.sqrt 2 ^ P.b * remTailConst P * E
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hbase : (0 : ℝ) ≤ Real.sqrt 2 ^ P.b * remTailConst P
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
              mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2.le _) (remTailConst_nonneg P))
                (Real.exp_pos _).le
            calc (Real.sqrt 2 ^ P.b * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))
                  * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                * (jbr tau ^ (P.a * (P.b + 1) / P.s) * remTailConst P)
                = (Real.sqrt 2 ^ P.b * remTailConst P
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                  * (jbr tau ^ (P.a * (P.b + 1) / P.s)
                    * Real.exp (-(remC4 P) * tau ^ (P.s - P.a))) := by ring
              _ ≤ (Real.sqrt 2 ^ P.b * remTailConst P
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) * E :=
                  mul_le_mul_of_nonneg_left (hE tau h0) hbase
              _ = Real.sqrt 2 ^ P.b * remTailConst P * E
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) := by ring
    -- ### Assembling the two ranges and summing over `k`
    have hcomb : ∀ k : SchurTest.Lat d,
        (∫⁻ t in Set.Ici (0 : ℝ),
            SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ENNReal.ofReal (((2 : ℝ) ^ P.b * W + Real.sqrt 2 ^ P.b * remTailConst P * E)
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
      intro k
      rw [hsplit, add_mul, ENNReal.ofReal_add
        (mul_nonneg hCnear (Real.exp_pos _).le) (mul_nonneg hCfar (Real.exp_pos _).le)]
      exact le_trans (lintegral_union_le _ _ _) (add_le_add (hnear k) (hfar k))
    have hsum : Summable (fun k : SchurTest.Lat d =>
        ((2 : ℝ) ^ P.b * W + Real.sqrt 2 ^ P.b * remTailConst P * E)
          * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) :=
      (summable_exp_neg_latticeNorm_comp (betastar_pos P) (s_pos P) (s_le_one P)
        (injective_sub_left l.val)).mul_left _
    rw [SchurTest.colSum]
    calc (∑' k : SchurTest.Lat d, ∫⁻ t in Set.Ici (0 : ℝ),
            SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
        ≤ ∑' k : SchurTest.Lat d, ENNReal.ofReal
            (((2 : ℝ) ^ P.b * W + Real.sqrt 2 ^ P.b * remTailConst P * E)
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) :=
          ENNReal.tsum_le_tsum hcomb
      _ = ENNReal.ofReal (∑' k : SchurTest.Lat d,
            ((2 : ℝ) ^ P.b * W + Real.sqrt 2 ^ P.b * remTailConst P * E)
              * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (by linarith) (Real.exp_pos _).le) hsum).symm
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ P.b * W + Real.sqrt 2 ^ P.b * remTailConst P * E)
            * Echo.echoLatConstD (d := d) (betastar P) P.s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left
            (tsum_exp_neg_latticeNorm_comp_le (betastar_pos P) (s_pos P) (s_le_one P)
              (injective_sub_left l.val)) (by linarith)

end LandauDamping.Density
