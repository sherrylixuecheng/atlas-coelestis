import LandauDamping.Limit.GlobalData.ModulusSameExponent

/-!
# The same-exponent workhorse with the constant bound **before** the field

`Limit/GlobalData/ModulusSameExponent.lean` proves the honest same-exponent trade

    Ψ_{r,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}}   whenever  μ < λ₀ ,

for one field `c` carrying `GevBound λ₀ P.s G c`. This file states the same estimate **quantified
the other way round**: the constant first, then every field of the envelope class

    { c : GevBound λ₀ P.s G c } .

That is not a cosmetic reordering. Three consumers need the constant chosen before the field:

* `Limit/GlobalData/Integrability.lean` — a dominated-convergence majorant must dominate the
  integrand at *every* time of a window at once, and the family `t ↦ S.a t α` is a different field
  at each time;
* `Limit/GlobalData/EnergyDeriv.lean` — Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  wants one bound outside the time quantifier, and `Limit.exists_bound_gevEnergyDeriv` states
  exactly that;
* `Limit/GlobalData/QuadPairingSameExponent.lean`'s product majorant, whose second slot is bounded
  by its own constant rather than by its decay.

The reordering is legitimate here and was *not* legitimate for the single-field form only because
`Limit.gevSameExponentConst` is explicit: it depends on `P`, the Sobolev order `r`, the weight
radius `μ`, the envelope radius `λ₀` and the envelope constant `G`, and on nothing about `c`.

⚠ **This replaces `Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order` and
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order`** (`Limit/GlobalData/Envelope.lean`),
which have the same class-uniform shape but buy it with the exponent gap `P.s < P.sstar` and are
**false at equal exponents** (`MATH-MAIN-same-exponent` carries the counterexample). The price of
the replacement is the radius-gap hypothesis `μ < λ₀` in place of the pinned form's `0 ≤ μ`, and
that price is free on the datum path: the solution carrier of `Limit/Existence/Gevrey/` has an
envelope at *every* radius below `P.lam1`, while every weight radius the construction asks for is
`lam P t < P.lam1` (`LandauDamping.lam_lt_lam1`).

## The two margins

The linear form is stated at the margin `(λ₀−μ)/4` and the squared form at `(λ₀−μ)/2`, matching
the pinned lemmas' `λ'/4` and `λ'/2` slot for slot so that the consumers' arithmetic transcribes
with `λ'` replaced by the gap `λ₀ − μ`. The linear form's own proof has `(λ₀−μ)/2` available and
throws half of it away; nothing downstream wants the sharper constant.

## Interval and regime

Every `d`, every `P`, every real Sobolev order `r` (**no sign condition**), every real `μ < λ₀`
(**no sign condition on `μ`**), every real `G`. No time, no multi-index, no solution.
`LDParameters.hs` is used nowhere.

## Source

No source label: these are the class-uniform same-exponent forms of `Limit/GlobalData/Envelope.lean`'s
helpers, which carry none either.

## Main theorems

* `exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`
* `exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- **The same-exponent trade, class-uniform**: one constant serves every field carrying
`GevBound λ₀ P.s G`.

    Ψ_{r,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−((λ₀−μ)/4)⟨k,η⟩^{P.s}}   for every such `c` ,

with `K = Limit.gevSameExponentConst P r μ λ₀ G`, chosen before `c`.

This is the same-exponent replacement for
`Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order`, whose `0 ≤ μ` is traded for the radius
gap `μ < λ₀`. **`LDParameters.hs` is never used.**

Interval and regime: every `d`, every `P`, every real `r`, every real `μ < λ₀` (**no sign condition
on `μ`**), every real `G`.

Faithfulness: exact (helper; no source label). -/
theorem exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class (P : LDParameters d)
    {r mu lam0 : ℝ} (hgap : mu < lam0) (G : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam0 P.s G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        sobolevGevreyWeight r mu P.s k η * ‖c k η‖
          ≤ K * Real.exp (-((lam0 - mu) / 4 * mixedBracket k η ^ P.s)) := by
  refine ⟨gevSameExponentConst P r mu lam0 G, gevSameExponentConst_nonneg P hgap G,
    fun c hc k η => ?_⟩
  have hX : (0 : ℝ) ≤ mixedBracket k η ^ P.s :=
    Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hexp : Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s))
      ≤ Real.exp (-((lam0 - mu) / 4 * mixedBracket k η ^ P.s)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  refine (sobolevGevreyWeight_mul_norm_le_sameExponent P hgap hc k η).trans ?_
  exact mul_le_mul_of_nonneg_left hexp (gevSameExponentConst_nonneg P hgap G)

/-- **The squared class-uniform form**, which is the shape the weighted coefficient square's
integrand `Ψ²‖·‖²` reads:

    Ψ_{r,μ,s}(k,η)²·‖c(k,η)‖² ≤ K·e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}} .

The linear form at the quarter-margin, squared; the constant is its square. This is the
same-exponent replacement for `Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order`.

Interval and regime: as the linear form.

Faithfulness: exact (helper; no source label). -/
theorem exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class (P : LDParameters d)
    {r mu lam0 : ℝ} (hgap : mu < lam0) (G : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam0 P.s G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        sobolevGevreyWeight r mu P.s k η ^ 2 * ‖c k η‖ ^ 2
          ≤ K * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P (r := r) hgap G
  refine ⟨K ^ 2, sq_nonneg K, fun c hc k η => ?_⟩
  have h1 := hK c hc k η
  have hsq : (K * Real.exp (-((lam0 - mu) / 4 * mixedBracket k η ^ P.s))) ^ 2
      = K ^ 2 * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [← mul_pow]
  calc (sobolevGevreyWeight r mu P.s k η * ‖c k η‖) ^ 2
      ≤ (K * Real.exp (-((lam0 - mu) / 4 * mixedBracket k η ^ P.s))) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (sobolevGevreyWeight_pos _ _ _ k η).le (norm_nonneg _)) h1 2
    _ = _ := hsq

end

end Limit

end LandauDamping
