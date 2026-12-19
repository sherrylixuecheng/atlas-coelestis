import LandauDamping.Limit.GlobalData.Envelope
import LandauDamping.Limit.Existence.Gevrey.Terms
import LandauDamping.Limit.Forcing.Assembly

/-!
# The envelope workhorse **at the same Gevrey exponent**, for regularized families

`Limit/GlobalData/Modulus.lean`'s `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` beats the
Sobolev–Gevrey weight `Ψ_{r,μ,s}` — whose Gevrey factor is `e^{μ⟨k,η⟩^{P.s}}` — against a Gevrey
envelope at a **single** radius `λ'`, at **every** weight radius `μ ≥ 0`. It can only do that by
spending the exponent gap `P.s < P.sstar` (`LDParameters.hs`): the envelope's exponent `P.sstar`
strictly dominates the weight's `P.s`, so `μ⟨k,η⟩^{P.s}` is absorbable into an arbitrarily small
multiple of `λ'⟨k,η⟩^{P.sstar}` however large `μ` is.

**At `P.sstar = P.s` that lemma is false** (register entry `MATH-MAIN-same-exponent` carries the
counterexample): a single envelope `e^{−λ'⟨k,η⟩^{P.s}}` cannot beat `e^{+μ⟨k,η⟩^{P.s}}` once
`μ > λ'`, and nothing in its hypotheses relates the two radii. It is not repairable by a retype.

## What replaces it, and why the consumers never needed the gap

The objects `Limit/GlobalData/Forcing.lean` and `Limit/GlobalData/QuadCancel.lean` actually feed
that workhorse are always `S_ε`-regularized — `Limit.sepsMoment ε a α` — and those carry a Gevrey
envelope at **every** radius, not one, by the landed `Limit.gevBound_sepsMoment`
(`Limit/Existence/Gevrey/Terms.lean`, already generic over any exponent `0 < p < 2`, in particular
over `P.s`): the outer Gaussian `e^{−ε²⟨k,η⟩²/2}` present in every Leibniz summand pays for any
`e^{+λ⟨k,η⟩^{P.s}}` whatsoever, because `P.s < 2`.

So the hypothesis this module runs on is not "an envelope at one radius at the *larger* exponent"
but "an envelope at **every** radius at the exponent the weight itself uses":

    GevBoundEveryRadius P.s c  ↔  ∀ λ ≥ 0, ∃ G, GevBound λ P.s G c .

Against that, the workhorse is a two-line trade with **no exponent gap anywhere**: read the
envelope at the radius `μ + λ' + 1`, spend `μ` on the weight's Gevrey factor, spend `1` on the
weight's polynomial factor `⟨k,η⟩^{r}` through `Analysis.rpow_mul_exp_neg_rpow_le`, and keep `λ'`
as the conclusion's margin. Every radius `μ` and every order `r` is admissible, exactly as before,
and the conclusion's exponent is `P.s` rather than `P.sstar`.

`gevBoundEveryRadius_of_gevBound_sstar` records that the hypothesis is *weaker* than the pinned
lemma's: an `sstar`-envelope at one positive radius implies the every-radius `P.s` envelope, by the
same `GevreyGaussianScalar.rpow_le_mul_add_const` trade the pinned lemma performs internally. That
is the precise sense in which this module supersedes rather than duplicates it.

## Interval and regime

Every `d`, every `P`, every real Sobolev order `r` (**no sign condition**), every weight radius
`μ ≥ 0`, every margin `λ' > 0`, every coefficient field carrying an every-radius envelope at
`P.s`. No time, no multi-index, no solution.

## Source

No source label: these are the same-exponent forms of `Limit/GlobalData/Modulus.lean`'s and
`Limit/GlobalData/Envelope.lean`'s helpers, which carry none either. The mathematics they serve is
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (`eq:P08-main`'s carriers) read at
`cleanLD.tex` `thm:MV`'s single Gevrey exponent.

## Main declarations

* `GevBoundEveryRadius` -- a Gevrey envelope at every radius, at one fixed exponent.
* `gevBoundEveryRadius_sepsMoment` -- `Limit.sepsMoment` has one, at `P.s`, from a polynomial
  order-`0` budget alone.
* `gevBoundEveryRadius_sepsMomentTerm` -- so does one Leibniz summand of it.
* `gevBoundEveryRadius_of_pos` -- every positive radius suffices.
* `gevBoundEveryRadius_of_gevBound_sstar` -- so does anything with a single `P.sstar`-envelope.
* `exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le` -- the pointwise workhorse from a
  single envelope, bought with the radius gap `μ < λ₀` rather than an exponent gap.
* `exists_sobolevGevreyWeight_everyRadius_exp_le` -- its every-radius corollary.
* `exists_sq_sobolevGevreyWeight_everyRadius_exp_le`, `weightedCoeffSq_ne_top_of_everyRadius`,
  `weightedCoeffSq_ne_top_of_gevBound_sameExponent`.
* `exists_norm_gevreyMul_everyRadius_exp_le` -- the Gevrey-weighted carrier, same exponent.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The hypothesis: an envelope at every radius, at one exponent -/

/-- **A Gevrey envelope at every radius, at the fixed exponent `s`.**

    ∀ λ ≥ 0, ∃ G, ∀ k η, e^{λ⟨k,η⟩^{s}}‖c(k,η)‖ ≤ G .

The constant `G` is allowed to depend on `λ` — it must, since it blows up as `λ → ∞` for every
nonzero `c`. This is what `S_ε`-regularization buys (`gevBoundEveryRadius_sepsMoment`), and it is
what the same-exponent workhorse below consumes in place of `LDParameters.hs`. -/
def GevBoundEveryRadius (s : ℝ) (c : MixedCoeffField d d) : Prop :=
  ∀ lam : ℝ, 0 ≤ lam → ∃ G : ℝ, GevBound lam s G c

/-! ## Two producers -/

/-- **`Limit.sepsMoment` has an every-radius Gevrey envelope at `P.s`**, from a polynomial
order-`0` budget on the data family alone.

This is the landed `Limit.gevBound_sepsMoment` read at `s := P.s`, where `0 < P.s < 2` follows from
`P.hs_lo`, `P.hs` and `P.hsstar`. **Nothing about `P.sstar` is used** beyond `P.s < P.sstar ≤ 1`
placing `P.s` below `2`; the Gaussian `e^{−ε²⟨k,η⟩²/2}` is what actually pays.

Regime: every `d`, every `P`, every `ε > 0`, every multi-index.
Faithfulness: exact (helper; no source label). -/
theorem gevBoundEveryRadius_sepsMoment (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    {Sb : (Fin d → ℕ) → ℝ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (henv : ∀ β, EnvBound 0 (Sb β) (a β)) (α : Fin d → ℕ) :
    GevBoundEveryRadius P.s (sepsMoment ε a α) := by
  have hs0 : (0 : ℝ) < P.s := by
    have h := P.hs_lo
    linarith
  have hs2 : P.s < 2 := by
    have h1 := P.hs
    have h2 := P.hsstar
    linarith
  exact fun lam hlam => ⟨_, gevBound_sepsMoment hε hlam hs0 hs2 henv α⟩

/-- **One Leibniz summand of `Limit.sepsMoment` has an every-radius Gevrey envelope at `P.s`**,
from a bare sup bound on its datum.

`Limit.gevBound_sepsMomentTerm` (`Limit/Existence/Gevrey/Terms.lean`, generic over any exponent
`0 < s < 2`) read at `s := P.s`. The Gaussian `e^{−ε²⟨k,η⟩²/2}` carried by
`Limit.sepsMomentTerm` pays for every radius, so the datum needs no Gevrey decay of its own —
only `EnvBound 0`.

Regime: every `d`, every `P`, every `ε > 0`, every pair of multi-indices, every real `S`.
Faithfulness: exact (helper; no source label). -/
theorem gevBoundEveryRadius_sepsMomentTerm (P : LDParameters d) {ε S : ℝ} (hε : 0 < ε)
    (α γ : Fin d → ℕ) {c : MixedCoeffField d d} (h : EnvBound 0 S c) :
    GevBoundEveryRadius P.s (sepsMomentTerm ε α γ c) := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs2 : P.s < 2 := by
    have h1 := s_le_one P
    linarith
  exact fun lam hlam => ⟨_, gevBound_sepsMomentTerm hε hlam hs0 hs2 α γ h⟩

/-- **An envelope at every *positive* radius is an envelope at every nonnegative radius**, by
`Limit.GevBound.mono_radius`. The producers that need a strictly positive radius internally
(`Limit.gevBound_shearMulCoeff_bracket_of_support`) reach `GevBoundEveryRadius` through this.

Regime: every `d`, every `s ≥ 0`, every coefficient field.
Faithfulness: exact (helper; no source label). -/
theorem gevBoundEveryRadius_of_pos {s : ℝ} (hs : 0 ≤ s) {c : MixedCoeffField d d}
    (h : ∀ lam : ℝ, 0 < lam → ∃ G : ℝ, GevBound lam s G c) : GevBoundEveryRadius s c := by
  intro lam hlam
  obtain ⟨G, hG⟩ := h (lam + 1) (by linarith)
  exact ⟨G, hG.mono_radius (by linarith) hs⟩

/-- **A single Gevrey envelope at the larger exponent `P.sstar` implies the every-radius envelope
at `P.s`.**

This is the exponent trade `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` performs internally,
isolated: at `ρ = P.s/P.sstar < 1`, `GevreyGaussianScalar.rpow_le_mul_add_const` gives
`⟨k,η⟩^{P.s} ≤ δ⟨k,η⟩^{P.sstar} + C_δ` at every `δ > 0`, and `δ := λ'/(λ+1)` makes
`λ·δ ≤ λ'` whatever `λ` is.

It is recorded here for exactly one reason: it shows the same-exponent workhorse's hypothesis is
**weaker** than the pinned lemma's, so every existing consumer of the pinned lemma can be routed
through this module without losing anything. It is *not* a way to reinstate the gap — a caller that
holds only a `P.s`-envelope at one radius still cannot use it.

Regime: every `d`, every `P`, every `λ' > 0`, every real `G`, every coefficient field.
Faithfulness: exact (helper; no source label). -/
theorem gevBoundEveryRadius_of_gevBound_sstar (P : LDParameters d) {lam' G : ℝ} (hlam' : 0 < lam')
    {c : MixedCoeffField d d} (h : GevBound lam' P.sstar G c) :
    GevBoundEveryRadius P.s c := by
  have hs0 : (0 : ℝ) < P.s := by
    have h1 := P.hs_lo
    linarith
  have hss0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs
    linarith
  have hrho0 : (0 : ℝ) ≤ P.s / P.sstar := (div_pos hs0 hss0).le
  have hrho1 : P.s / P.sstar < 1 := by rw [div_lt_one hss0]; exact P.hs
  intro lam hlam
  have hden : (0 : ℝ) < lam + 1 := by linarith
  have hdelta : (0 : ℝ) < lam' / (lam + 1) := div_pos hlam' hden
  obtain ⟨Cr, hCr0, hCr⟩ := GevreyGaussianScalar.rpow_le_mul_add_const hrho0 hrho1 hdelta
  -- `λ·δ ≤ λ'`: the whole point of the `lam + 1` in the denominator
  have hlamdelta : lam * (lam' / (lam + 1)) ≤ lam' := by
    rw [mul_div_assoc'] at *
    rw [div_le_iff₀ hden]
    nlinarith [hlam, hlam'.le]
  refine ⟨Real.exp (lam * Cr) * G, fun k η => ?_⟩
  have hX0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hB0 : (0 : ℝ) ≤ mixedBracket k η ^ P.sstar := Real.rpow_nonneg hX0 _
  -- the exponent trade, at the shifted `δ`
  have hpow : (mixedBracket k η ^ P.sstar) ^ (P.s / P.sstar) = mixedBracket k η ^ P.s := by
    rw [← Real.rpow_mul hX0]
    congr 1
    field_simp
  have hCB : mixedBracket k η ^ P.s
      ≤ lam' / (lam + 1) * mixedBracket k η ^ P.sstar + Cr := by
    rw [← hpow]
    exact hCr _ hB0
  have hlin : lam * mixedBracket k η ^ P.s
      ≤ lam' * mixedBracket k η ^ P.sstar + lam * Cr := by
    nlinarith [mul_le_mul_of_nonneg_left hCB hlam,
      mul_le_mul_of_nonneg_right hlamdelta hB0]
  have hexp : Real.exp (lam * mixedBracket k η ^ P.s)
      ≤ Real.exp (lam * Cr) * Real.exp (lam' * mixedBracket k η ^ P.sstar) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hkey := h k η
  have hnn : (0 : ℝ) ≤ ‖c k η‖ := norm_nonneg _
  calc Real.exp (lam * mixedBracket k η ^ P.s) * ‖c k η‖
      ≤ Real.exp (lam * Cr) * Real.exp (lam' * mixedBracket k η ^ P.sstar) * ‖c k η‖ :=
        mul_le_mul_of_nonneg_right hexp hnn
    _ = Real.exp (lam * Cr)
          * (Real.exp (lam' * mixedBracket k η ^ P.sstar) * ‖c k η‖) := by ring
    _ ≤ Real.exp (lam * Cr) * G :=
        mul_le_mul_of_nonneg_left hkey (Real.exp_pos _).le

/-! ## The pointwise workhorse, at the same exponent -/

/-- **The explicit constant of the same-exponent trade**, bound *before* the field:

    K(r, μ, λ₀, G) = max(G,0)·(p/(s·δ))^{p/s}·e^{−p/s} ,   p = max(r,0),  δ = (λ₀−μ)/2 .

`max G 0` rather than `G` only so that the constant is manifestly nonnegative without an inhabitant
of the class to read `GevBound.nonneg` off; on a nonempty class the two agree.

Interval and regime: every `d`, every `P`, every real `r`, `μ`, `λ₀`, `G`. -/
def gevSameExponentConst (P : LDParameters d) (r mu lam0 G : ℝ) : ℝ :=
  max G 0 * polyGevAbsorbConst (max r 0) ((lam0 - mu) / 2) P.s

theorem gevSameExponentConst_nonneg (P : LDParameters d) {r mu lam0 : ℝ} (hgap : mu < lam0)
    (G : ℝ) : 0 ≤ gevSameExponentConst P r mu lam0 G := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hdel0 : (0 : ℝ) < (lam0 - mu) / 2 := by linarith
  refine mul_nonneg (le_max_right _ _) ?_
  exact polyGevAbsorbConst_nonneg (le_max_right _ _) hdel0.le hs0.le

/-- **The same-exponent trade at the explicit constant `Limit.gevSameExponentConst`** — the
pointwise form of `Limit.exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le`, with the constant
named rather than existentially quantified.

This is the form every **class-uniform** consumer needs (a dominated-convergence majorant, or any
bound that must be chosen before the field it applies to): the constant depends on `P`, `r`, the
weight radius `μ`, the envelope radius `λ₀` and the envelope constant `G`, and on nothing else.

Interval and regime: every `d`, every `P`, every real `r`, every real `μ < λ₀` (**no sign condition
on `μ`**), every real `G`, every coefficient field carrying the envelope.

Faithfulness: exact (helper; no source label). -/
theorem sobolevGevreyWeight_mul_norm_le_sameExponent (P : LDParameters d)
    {r mu lam0 G : ℝ} (hgap : mu < lam0) {c : MixedCoeffField d d}
    (hc : GevBound lam0 P.s G c) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu P.s k η * ‖c k η‖
      ≤ gevSameExponentConst P r mu lam0 G
          * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hdel0 : (0 : ℝ) < (lam0 - mu) / 2 := by linarith
  have hp0 : (0 : ℝ) ≤ max r 0 := le_max_right _ _
  rw [gevSameExponentConst]
  -- the constant is stated at `max G 0`; the envelope is read there too, so nothing is lost
  set Gm : ℝ := max G 0 with hGmdef
  have hG0 : (0 : ℝ) ≤ Gm := le_max_right _ _
  have hcG : GevBound lam0 P.s Gm c := hc.mono (le_max_left _ _)
  have hX1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
  have hX0 : (0 : ℝ) < mixedBracket k η := lt_of_lt_of_le zero_lt_one hX1
  have hrnn : (0 : ℝ) ≤ mixedBracket k η ^ r := Real.rpow_nonneg hX0.le _
  have hnorm : ‖c k η‖ ≤ Gm * Real.exp (-(lam0 * mixedBracket k η ^ P.s)) :=
    hcG.norm_le_exp_neg k η
  have hw : sobolevGevreyWeight r mu P.s k η
      = mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ P.s) := rfl
  have hlead : (0 : ℝ) ≤ mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ P.s) :=
    mul_nonneg hrnn (Real.exp_pos _).le
  have hsurp : mixedBracket k η ^ r ≤ mixedBracket k η ^ max r 0 :=
    Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have habs : mixedBracket k η ^ max r 0
        * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s))
      ≤ polyGevAbsorbConst (max r 0) ((lam0 - mu) / 2) P.s := by
    rw [polyGevAbsorbConst]
    exact Analysis.rpow_mul_exp_neg_rpow_le (p := max r 0) (lam := (lam0 - mu) / 2) (s := P.s)
      (u := mixedBracket k η) hp0 hdel0 hs0 hX0.le
  have hexpid : Real.exp (mu * mixedBracket k η ^ P.s)
        * Real.exp (-(lam0 * mixedBracket k η ^ P.s))
      = Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s))
        * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc sobolevGevreyWeight r mu P.s k η * ‖c k η‖
      = mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ P.s) * ‖c k η‖ := by rw [hw]
    _ ≤ mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ P.s)
          * (Gm * Real.exp (-(lam0 * mixedBracket k η ^ P.s))) :=
        mul_le_mul_of_nonneg_left hnorm hlead
    _ = Gm * (mixedBracket k η ^ r * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)))
          * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) := by
        rw [show mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ P.s)
              * (Gm * Real.exp (-(lam0 * mixedBracket k η ^ P.s)))
            = Gm * mixedBracket k η ^ r
              * (Real.exp (mu * mixedBracket k η ^ P.s)
                * Real.exp (-(lam0 * mixedBracket k η ^ P.s))) from by ring, hexpid]
        ring
    _ ≤ Gm * (mixedBracket k η ^ max r 0
            * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)))
          * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsurp (Real.exp_pos _).le) hG0
    _ ≤ Gm * polyGevAbsorbConst (max r 0) ((lam0 - mu) / 2) P.s
          * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hG0) (Real.exp_pos _).le


/-- **The Sobolev–Gevrey weight is beaten by a SINGLE Gevrey envelope at the weight's own exponent,
provided the envelope's radius strictly exceeds the weight's**:

    Ψ_{r,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}}   whenever  μ < λ₀ .

This is the honest same-exponent trade, and it is where the radius gap `μ < λ₀` — **not** an
exponent gap — pays for everything: `μ` cancels the weight's Gevrey factor `e^{μ⟨k,η⟩^{P.s}}`,
half of the surplus `λ₀ − μ` absorbs the weight's polynomial factor `⟨k,η⟩^{r}` through
`Analysis.rpow_mul_exp_neg_rpow_le` at `p = max r 0` (legitimate because `⟨k,η⟩ ≥ 1`), and the other
half survives as the conclusion's margin. **`LDParameters.hs` is never used.**

⚠ Contrast with `Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order`, which needs *no* relation
between `μ` and `λ₀` because it spends the exponent gap `P.s < P.sstar` instead — and is false once
the exponents agree. A caller that can choose the envelope's radius above the weight's should use
this lemma; a caller that cannot should use the every-radius form below.

Interval and regime: every `d`, every `P`, every real `r`, every real `μ < λ₀` (**no sign
condition on `μ`**), every real `G`, every coefficient field.

Faithfulness: exact (helper; no source label). -/
theorem exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le (P : LDParameters d)
    {r mu lam0 G : ℝ} (hgap : mu < lam0) {c : MixedCoeffField d d}
    (hc : GevBound lam0 P.s G c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight r mu P.s k η * ‖c k η‖
        ≤ K * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s)) :=
  ⟨gevSameExponentConst P r mu lam0 G, gevSameExponentConst_nonneg P hgap G,
    fun k η => sobolevGevreyWeight_mul_norm_le_sameExponent P hgap hc k η⟩

/-- **The Sobolev–Gevrey weight is beaten by an every-radius Gevrey envelope at the weight's own
exponent**, with a stretched-exponential margin:

    Ψ_{r,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−λ'⟨k,η⟩^{P.s}} ,

for **any** real order `r`, **any** `μ ≥ 0` and **any** `λ' > 0`.

⚠ **This is not `Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order` with `P.sstar` renamed.**
That lemma takes an envelope at one radius and a strictly larger exponent, and is *false* at equal
exponents. Here the envelope is read at the radius `μ + 2λ'` — which the hypothesis supplies — and
`exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le` spends the surplus `2λ'` half on the
weight's polynomial factor and half on the margin. **`LDParameters.hs` is never used.**

The constant depends on `c` (through the envelope constant at that radius), unlike the pinned
lemma's, which is unavoidable — no single constant can work for the whole class.

Interval and regime: every `d`, every `P`, every real `r`, every `μ ≥ 0`, every `λ' > 0`, every
coefficient field with an every-radius envelope at `P.s`.

Faithfulness: exact (helper; no source label). -/
theorem exists_sobolevGevreyWeight_everyRadius_exp_le (P : LDParameters d) {r mu lam' : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') {c : MixedCoeffField d d}
    (hc : GevBoundEveryRadius P.s c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight r mu P.s k η * ‖c k η‖
        ≤ K * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
  obtain ⟨G, hG⟩ := hc (mu + 2 * lam') (by linarith)
  obtain ⟨K, hK0, hK⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le P (r := r) (mu := mu)
      (lam0 := mu + 2 * lam') (by linarith) hG
  refine ⟨K, hK0, fun k η => ?_⟩
  have h := hK k η
  rwa [show (mu + 2 * lam' - mu) / 2 = lam' by ring] at h

/-- **The squared form of the same-exponent workhorse**, which is the shape the weighted
coefficient square reads: its integrand is `Ψ²‖·‖²`. The linear form at the half-margin `λ'/2`,
squared; the constant is the square of that one.

Faithfulness: exact (helper; no source label). -/
theorem exists_sq_sobolevGevreyWeight_everyRadius_exp_le (P : LDParameters d) {r mu lam' : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') {c : MixedCoeffField d d}
    (hc : GevBoundEveryRadius P.s c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight r mu P.s k η ^ 2 * ‖c k η‖ ^ 2
        ≤ K * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
  obtain ⟨K, _hK0, hK⟩ :=
    exists_sobolevGevreyWeight_everyRadius_exp_le P (r := r) hmu (half_pos hlam') hc
  refine ⟨K ^ 2, sq_nonneg K, fun k η => ?_⟩
  have h1 := hK k η
  have hsq : (K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.s))) ^ 2
      = K ^ 2 * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [← mul_pow]
  calc (sobolevGevreyWeight r mu P.s k η * ‖c k η‖) ^ 2
      ≤ (K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.s))) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (sobolevGevreyWeight_pos _ _ _ k η).le (norm_nonneg _)) h1 2
    _ = _ := hsq

/-- **The weighted coefficient square is finite, at every order and every weight radius**, for an
every-radius envelope at `P.s`.

    𝓜_{Ψ_{r,μ,s}}(c) = ∑_k ∫ Ψ²‖c‖² dη ≠ ⊤ .

`Limit.weightedCoeffSq_ne_top_of_gevBound_order` at the same exponent — the exponent gap is
replaced by the every-radius hypothesis and nothing else changes.

Interval and regime: every `d`, every `P`, every real `r`, every `μ ≥ 0`, every coefficient field
with an every-radius envelope at `P.s` — no time, no multi-index, no solution.

Faithfulness: exact (helper; no source label). -/
theorem weightedCoeffSq_ne_top_of_everyRadius (P : LDParameters d) {r mu : ℝ} (hmu : 0 ≤ mu)
    {c : MixedCoeffField d d} (hc : GevBoundEveryRadius P.s c) :
    weightedCoeffSq (sobolevGevreyWeight r mu P.s) (mixedCoeffUncurry c) ≠ ⊤ := by
  have hs0 : (0 : ℝ) < P.s := by
    have h := P.hs_lo
    linarith
  obtain ⟨K, hK0, hK⟩ :=
    exists_sq_sobolevGevreyWeight_everyRadius_exp_le P (r := r) (lam' := 1) hmu zero_lt_one hc
  rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le)]
  have hle : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight r mu P.s k η ^ 2
          * ‖mixedCoeffUncurry c (k, η)‖ ^ 2))
      ≤ ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (K * Real.exp (-(1 * mixedBracket k η ^ P.s))) :=
    ENNReal.tsum_le_tsum fun k =>
      lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hK k η)
  exact ne_top_of_le_ne_top
    (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := K) hK0
      zero_lt_one hs0) hle

/-- **The weighted coefficient square is finite whenever a SINGLE Gevrey envelope at the weight's
own exponent sits at a strictly larger radius than the weight's**:

    μ < λ₀  ∧  GevBound λ₀ P.s G c   ⟹   𝓜_{Ψ_{r,μ,P.s}}(c) = ∑_k ∫ Ψ²‖c‖² dη ≠ ⊤ .

This is the shape a *raw*, un-regularized coefficient family can meet: it never has an envelope at
every radius, but the carrier of `Limit/Existence/Gevrey/` does carry one at every radius **below
`P.lam1`**, and `lam P t < P.lam1` at every `t ≥ 0`, so the gap `μ = lam P t < λ₀` is available at
each time separately.

`Limit.weightedCoeffSq_ne_top_of_gevBound_order` is the same conclusion bought with the exponent
gap `P.s < P.sstar` instead of the radius gap; this lemma is what replaces it once the two
exponents agree.

Interval and regime: every `d`, every `P`, every real `r`, every real `μ < λ₀` (**no sign
condition on `μ`**), every real `G` — no time, no multi-index, no solution.

Faithfulness: exact (helper; no source label). -/
theorem weightedCoeffSq_ne_top_of_gevBound_sameExponent (P : LDParameters d) {r mu lam0 G : ℝ}
    (hgap : mu < lam0) {c : MixedCoeffField d d} (h : GevBound lam0 P.s G c) :
    weightedCoeffSq (sobolevGevreyWeight r mu P.s) (mixedCoeffUncurry c) ≠ ⊤ := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hdel0 : (0 : ℝ) < (lam0 - mu) / 2 := by linarith
  obtain ⟨K, hK0, hK⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le P (r := r) hgap h
  -- the squared pointwise majorant, at the doubled margin `λ₀ − μ`
  have hKsq : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight r mu P.s k η ^ 2 * ‖c k η‖ ^ 2
        ≤ K ^ 2 * Real.exp (-((lam0 - mu) * mixedBracket k η ^ P.s)) := by
    intro k η
    have hsq : (K * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s))) ^ 2
        = K ^ 2 * Real.exp (-((lam0 - mu) * mixedBracket k η ^ P.s)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rw [← mul_pow]
    calc (sobolevGevreyWeight r mu P.s k η * ‖c k η‖) ^ 2
        ≤ (K * Real.exp (-((lam0 - mu) / 2 * mixedBracket k η ^ P.s))) ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg (sobolevGevreyWeight_pos _ _ _ k η).le (norm_nonneg _)) (hK k η) 2
      _ = _ := hsq
  rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le)]
  have hle : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight r mu P.s k η ^ 2
          * ‖mixedCoeffUncurry c (k, η)‖ ^ 2))
      ≤ ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (K ^ 2 * Real.exp (-((lam0 - mu) * mixedBracket k η ^ P.s))) :=
    ENNReal.tsum_le_tsum fun k =>
      lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hKsq k η)
  exact ne_top_of_le_ne_top
    (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := K ^ 2) (sq_nonneg K)
      (by linarith) hs0) hle

/-! ## The Gevrey-weighted carrier -/

/-- **The Gevrey-weighted carrier of an every-radius-bounded datum has a stretched-exponential
majorant at the same exponent, at every Sobolev order.**

    ‖gevreyMul P t r ĉ(k,η)‖ ≤ K·e^{−λ'⟨k,η⟩^{P.s}} .

`Limit.norm_gevreyMul` followed by `exists_sobolevGevreyWeight_everyRadius_exp_le` at the weight
radius `lam P t`. This is the same-exponent replacement for `Limit.exists_norm_gevreyMul_exp_le`.

Regime: every `d`, every `P`, every real `t` and `r`, every `λ' > 0`.
Faithfulness: exact (helper; no source label). -/
theorem exists_norm_gevreyMul_everyRadius_exp_le (P : LDParameters d) {lam' : ℝ} (hlam' : 0 < lam')
    (t r : ℝ) {c : MixedCoeffField d d} (hc : GevBoundEveryRadius P.s c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t r c k η‖ ≤ K * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevGevreyWeight_everyRadius_exp_le P (r := r)
    (mu := lam P t) (lam_pos P t).le hlam' hc
  refine ⟨K, hK0, fun k η => ?_⟩
  rw [norm_gevreyMul]
  exact hK k η

end

end Limit

end LandauDamping
