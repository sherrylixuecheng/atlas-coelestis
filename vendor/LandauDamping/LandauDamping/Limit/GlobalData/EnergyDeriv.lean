-- ⚠ **Import order is load-bearing here and the order below is not alphabetical on purpose.**
-- `AnalysisBase.FunctionSpaces.GevreyGaussianScalar` (reached through
-- `LandauDamping.Limit.GlobalData.Envelope` → `…GlobalData.Modulus`) has a deliberately thin
-- Mathlib closure, and when its module is merged *first* the resulting instance table resolves
-- `Module ℝ ℂ` as `LieAlgebra.ofAssociativeAlgebra.toModule`. That instance is defeq to the
-- normed-space one but does not unify with `NormedSpace.toIsBoundedSMul`, so
-- `IsBoundedSMul.continuousSMul` dead-ends and **every fresh `HasDerivAt (f : ℝ → ℂ)` statement in
-- the file fails to elaborate** with `failed to synthesize ContinuousSMul ℝ ℂ`
-- (`ContinuousLinearMap.smulRight`, which unfolds `HasDerivAt`, needs it). Listing
-- `LandauDamping.Limit.CauchyRepair.Energy` first fixes the table. Measured 2026-08-29 while
-- executing P22 item D4; register entry `HYG-P22-import-order-continuousSMul`.
import LandauDamping.Limit.CauchyRepair.Energy
import LandauDamping.Limit.CauchyRepair.PairingAlgebra
import LandauDamping.Limit.Forcing.Region
import LandauDamping.Limit.GlobalData.Envelope
import LandauDamping.Limit.GlobalData.ModulusSameExponentClass

/-!
# P22 Layer D item D4, part 1 — differentiating a Gevrey coefficient square at a **moving** radius

`Limit.sq_sobolevNormQ_hasDerivAt` (`Limit/CauchyRepair/Energy.lean`, P15a Layer H-C item 36)
differentiates `t ↦ 𝓜_{W}(a(t))` under `∑'_k ∫ dη` at a weight `W` that does **not** move with the
time. That is not the situation `eq:P09-E` is in: the energy functional `𝖰` of
`def:P01-quantities` is measured against `Ψ_{σ+1, λ(t), s}`, whose Gevrey **radius** is the
shrinking `λ†(t)`, and the whole point of the dissipation term is the derivative that the moving
radius contributes. This module supplies the engine at a moving radius; item D4 itself
(`Limit/GlobalData/Energy.lean`) is its consequence.

## What moves, and what it produces

At a frozen frequency `(k, η)` write `X = ⟨k,η⟩` and `B = X^{P.s}`. Then

    Ψ_{r,λ(t),s}(k,η)² · ‖a(t,k,η)‖²  =  X^{2r}·e^{2λ(t)B}·‖a(t,k,η)‖² ,

whose `t`-derivative is

    2λ̇(t)·X^{2r+P.s}·e^{2λ(t)B}·‖a‖²  +  2·X^{2r}e^{2λ(t)B}·Re(conj(a)·∂_t a)
      =  2λ̇(t)·Ψ_{r+P.s/2,λ(t),s}²·‖a‖²  +  2·Ψ_{r,λ(t),s}²·Re(conj(a)·∂_t a) .

**The first summand is the dissipation.** `LandauDamping.dissD` is the same finite sum of
functionals at the order `P.sigma + P.s/2 + 1` (`Gevrey/Dissipation.lean`), i.e. at exactly
`r + P.s/2` for `r = P.sigma + 1` — checked against that definition, not assumed. That is the
arithmetic which makes `(E)`'s left-hand side `𝖰(t) + 2∫(−λ̇)𝖣` rather than something else, and it
is why `Limit.gevEnergyDeriv`'s first summand carries the order shift `r + P.s/2` explicitly rather
than hiding it in an alias.

## The majorant, and why the radius gap pays for all of it

Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` needs one integrable function
dominating the frequency-wise derivative on a whole time window. Three factors have to be paid:

* `|λ̇(s)|` — bounded by `P.a·P.delta` at **every** real `s` (`Limit.abs_deriv_lam_le`), since
  `λ̇(s) = −a·δ·⟨s⟩^{−1−a}` and `⟨s⟩ ≥ 1` with `−1−a < 0`. No window is needed for this one.
* `Ψ_{r+P.s/2,λ(s),s}²‖a(s)‖²` — the moving radius is beaten by a fixed `μ ≥ λ(s)` through
  `LandauDamping.sobolevGevreyWeight_mono_lam`, and then the same-exponent workhorse
  `Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class` turns a Gevrey envelope
  at radius `λ₀ > μ` and the **same** exponent `P.s` into `K·e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}}`. **The
  fixed weight radius `μ` is arbitrary below `λ₀`**, which is what lets a *fixed* majorant serve a
  moving weight.
* `Ψ_{r,λ(s),s}²·|Re(conj(a)·∂_t a)|` — split as `(Ψ‖a‖)·(Ψ‖∂_t a‖)` and each factor beaten
  separately at margin `(λ₀−μ)/4`, the two halves recombining to `e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}}`.
  This is the one place a Gevrey envelope on the **vector field** is consumed;
  `Limit.gevBound_regProfileRhs` (`Limit/Existence/Gevrey/Terms.lean`) is what supplies it at the
  constructed solution, from the solution's *polynomial* envelope alone.

Nothing here needs `P.s < P.sstar`: the exponent gap the pinned workhorse used to spend is replaced
throughout by the **radius** gap `μ < λ₀`, which `Limit.gevWindowRhs_of_solution` supplies at
`μ = lam P 0` (`MATH-MAIN-same-exponent`).

## The measurability of the vector field is derived, not assumed

`hasDerivAt_integral_of_dominated_loc_of_deriv_le` wants `AEStronglyMeasurable` of the derivative
family at the base point. Rather than adding a hypothesis, `Limit.aestronglyMeasurable_of_slope`
gets it from the pointwise `HasDerivAt` itself: the derivative is the limit along
`s_n = t + 1/(n+1)` of the slopes of a family that `RegProfileSolution.hmeas` already measures, and
`MeasureTheory.aestronglyMeasurable_of_tendsto_ae` closes it. That keeps the engine free of any
measurability claim about `Limit.regProfileRhs`, which nothing in the tree proves.

## Interval and regime

A single real base time `t` with a radius `rad > 0`; every hypothesis is quantified on the **open**
window `Set.Ioo (t − rad) (t + rad)` and nothing is asked outside it. No sign condition on `t` — the
forward half-line enters only at the consumer, where `RegProfileSolution.heqn` is available. Every
`d`, every real Sobolev order `r`, every `μ ≥ 0` dominating `λ` on the window, every `λ' > 0`.
Nonvacuous: at `h ≡ 0`, `Fs ≡ 0` every hypothesis holds at `G = 0` and both sides are `0`.

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, the differentiation step of
`eq:P09-identity` feeding `eq:P09-E`; the source performs it in one line and it carries no label of
its own, so this module has no `alignment:` row.

## Main declarations

* `abs_deriv_lam_le` — `|λ̇| ≤ a·δ` at every real time.
* `gevEnergyDeriv` — the frequency-wise derivative of the Gevrey-weighted square.
* `hasDerivAt_sq_sobolevGevreyWeight_mul_norm` — the pointwise derivative.
* `exists_bound_gevEnergyDeriv` — the window-uniform integrable majorant.
* `weightedCoeffSq_toReal_hasDerivAt_of_gevBound` — the engine.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The radius' derivative is bounded, at every real time -/

/-- **`|λ̇(t)| ≤ a·δ`, unconditionally.** `Limit.deriv_lam_eq` evaluates the derivative as
`−(a·δ·⟨t⟩^{−1−a})`, and `⟨t⟩ ≥ 1` with `−1−a < 0` (`LDParameters.ha_lo`) makes the `rpow` at most
`1`. This is the factor that lets the majorant of `Limit.gevEnergyDeriv` be **time-free**: no window
and no horizon is needed to bound the radius' speed.

Regime: every `d`, every `P`, every real `t` — **no sign condition**.

Faithfulness: exact (helper; no source label). -/
theorem abs_deriv_lam_le (P : LDParameters d) (t : ℝ) :
    |deriv (lam P) t| ≤ P.a * P.delta := by
  have hjbr : jbr t ^ (-1 - P.a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr t) (by linarith [P.ha_lo])
  have hjbr0 : (0 : ℝ) ≤ jbr t ^ (-1 - P.a) := Real.rpow_nonneg (jbr_pos t).le _
  have had : (0 : ℝ) ≤ P.a * P.delta := mul_nonneg P.ha_lo.le P.hdelta.le
  rw [deriv_lam_eq, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [had, hjbr, hjbr0]

/-! ## The frequency-wise derivative -/

/-- **The frequency-wise derivative of the Gevrey-weighted coefficient square**, at a moving radius:

    ∂_s [ Ψ_{r,λ(s),s}(k,η)²·‖h(s,k,η)‖² ]
      = 2λ̇(s)·Ψ_{r+P.s/2,λ(s),s}(k,η)²·‖h(s,k,η)‖²
        + 2·Ψ_{r,λ(s),s}(k,η)²·Re( conj(h(s,k,η))·F(k,η) ) .

Named so that the integrable-domination hypothesis of the engine below can be stated against it,
exactly as `Limit.energyDeriv` is named for the fixed-weight engine.

⚠ **The order shift in the first summand is `+ P.s/2`, not `+ P.s`**, because the summand carries
`X^{2r+P.s}` and the weight is squared. At `r = P.sigma + 1` the shifted order is
`P.sigma + P.s/2 + 1`, which is `LandauDamping.dissD`'s own order (`Gevrey/Dissipation.lean`). -/
def gevEnergyDeriv (P : LDParameters d) (r : ℝ) (h : ℝ → MixedCoeffField d d)
    (F : MixedCoeffField d d) (s : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * deriv (lam P) s * sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2
      * ‖h s k η‖ ^ 2
    + 2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
      * ((starRingEnd ℂ) (h s k η) * F k η).re

theorem gevEnergyDeriv_apply (P : LDParameters d) (r : ℝ) (h : ℝ → MixedCoeffField d d)
    (F : MixedCoeffField d d) (s : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    gevEnergyDeriv P r h F s k η
      = 2 * deriv (lam P) s * sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2
          * ‖h s k η‖ ^ 2
        + 2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
          * ((starRingEnd ℂ) (h s k η) * F k η).re := rfl

/-- **The pointwise derivative.** Product rule on `X^{2r}·e^{2λ(s)B}·‖h(s)‖²`: the exponential's
derivative is `Real.HasDerivAt.exp` composed with `Limit.differentiable_lam`, and the squared
norm's is `AbstractODE.normSq_hasDerivAt` at `H = 𝕜 = ℂ` (the frozen fibre is a curve in `ℂ`).

The two order identities that make the value come out as `Limit.gevEnergyDeriv` are
`X^{2(r+P.s/2)} = X^{2r}·X^{P.s}` and `e^{λ}² = e^{2λ}`, both `Real.rpow_add`/`Real.exp_add` on the
strictly positive base `⟨k,η⟩` (`Limit.mixedBracket_pos`).

Regime: every `d`, every real `r`, every real `s` — **no sign condition** — every `(k, η)`.

Faithfulness: exact (helper; no source label). -/
theorem hasDerivAt_sq_sobolevGevreyWeight_mul_norm (P : LDParameters d) (r : ℝ)
    (h : ℝ → MixedCoeffField d d) (F : MixedCoeffField d d) {s : ℝ}
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hd : HasDerivAt (fun σ => h σ k η) (F k η) s) :
    HasDerivAt (fun σ => (sobolevGevreyWeight r (lam P σ) P.s k η * ‖h σ k η‖) ^ 2)
      (gevEnergyDeriv P r h F s k η) s := by
  have hXpos : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  set X : ℝ := mixedBracket k η with hXdef
  set B : ℝ := X ^ P.s with hBdef
  set A : ℝ := X ^ r with hAdef
  -- the radius, and the exponential factor
  have hlamd : HasDerivAt (lam P) (deriv (lam P) s) s := (differentiable_lam P s).hasDerivAt
  have hlin : HasDerivAt (fun σ : ℝ => 2 * lam P σ * B) (2 * deriv (lam P) s * B) s :=
    (hlamd.const_mul 2).mul_const B
  have hexp : HasDerivAt (fun σ : ℝ => Real.exp (2 * lam P σ * B))
      (Real.exp (2 * lam P s * B) * (2 * deriv (lam P) s * B)) s := hlin.exp
  -- the squared norm
  have hnorm : HasDerivAt (fun σ : ℝ => ‖h σ k η‖ ^ 2)
      (2 * RCLike.re (inner ℂ (h s k η) (F k η))) s :=
    AbstractODE.normSq_hasDerivAt (𝕜 := ℂ) hd
  have hprod := (hexp.mul hnorm).const_mul (A ^ 2)
  -- the two shapes agree, as functions
  have hfun : (fun σ : ℝ => (sobolevGevreyWeight r (lam P σ) P.s k η * ‖h σ k η‖) ^ 2)
      = fun σ : ℝ => A ^ 2 * (Real.exp (2 * lam P σ * B) * ‖h σ k η‖ ^ 2) := by
    funext σ
    have hw : sobolevGevreyWeight r (lam P σ) P.s k η = A * Real.exp (lam P σ * B) := rfl
    have hsq : Real.exp (lam P σ * B) ^ 2 = Real.exp (2 * lam P σ * B) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hw, mul_pow, mul_pow, hsq]
    ring
  -- and the two derivative values agree
  have hpow : (X ^ (r + P.s / 2)) ^ 2 = A ^ 2 * B := by
    rw [hAdef, hBdef, sq, sq, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos,
      ← Real.rpow_add hXpos]
    congr 1
    ring
  have hval : A ^ 2 * (Real.exp (2 * lam P s * B) * (2 * deriv (lam P) s * B)
        * ‖h s k η‖ ^ 2
      + Real.exp (2 * lam P s * B) * (2 * RCLike.re (inner ℂ (h s k η) (F k η))))
      = gevEnergyDeriv P r h F s k η := by
    have hw1 : sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2
        = A ^ 2 * B * Real.exp (2 * lam P s * B) := by
      have hw : sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η
          = X ^ (r + P.s / 2) * Real.exp (lam P s * B) := rfl
      have hsq : Real.exp (lam P s * B) ^ 2 = Real.exp (2 * lam P s * B) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hw, mul_pow, hsq, hpow]
    have hw2 : sobolevGevreyWeight r (lam P s) P.s k η ^ 2
        = A ^ 2 * Real.exp (2 * lam P s * B) := by
      have hw : sobolevGevreyWeight r (lam P s) P.s k η = A * Real.exp (lam P s * B) := rfl
      have hsq : Real.exp (lam P s * B) ^ 2 = Real.exp (2 * lam P s * B) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hw, mul_pow, hsq]
    have hre : RCLike.re (inner ℂ (h s k η) (F k η))
        = ((starRingEnd ℂ) (h s k η) * F k η).re := by
      simp only [RCLike.inner_apply, RCLike.re_to_complex]
      rw [mul_comm]
    rw [gevEnergyDeriv, hw1, hw2, hre]
    ring
  rw [hfun, ← hval]
  exact hprod

/-! ## The window-uniform majorant -/

/-- **A stretched-exponential profile is `coeffMeasure`-integrable.** The Bochner companion of
`Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`, which is stated in `[0,∞]`; Mathlib's
dominated differentiation wants `MeasureTheory.Integrable`.

Regime: every `d`, every `K ≥ 0`, every `gap > 0`, every `sx > 0`.

Faithfulness: exact (helper; no source label). -/
theorem integrable_const_mul_exp_neg_mixedBracket_rpow {K gap sx : ℝ}
    (hK : 0 ≤ K) (hgap : 0 < gap) (hs : 0 < sx) :
    Integrable (fun p : CoeffIndex d d => K * Real.exp (-(gap * mixedBracket p.1 p.2 ^ sx)))
      (coeffMeasure d d) := by
  have hfib : ∀ k : LatticeVec d, Measurable fun η : EuclideanSpace ℝ (Fin d) =>
      K * Real.exp (-(gap * mixedBracket k η ^ sx)) := by
    intro k
    exact (Measurable.exp
      (((continuous_mixedBracket_rpow sx k).measurable.const_mul gap).neg)).const_mul K
  have hmeas : Measurable fun p : CoeffIndex d d =>
      K * Real.exp (-(gap * mixedBracket p.1 p.2 ^ sx)) := measurable_weight_uncurry hfib
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have henorm : ∀ p : CoeffIndex d d,
      ‖K * Real.exp (-(gap * mixedBracket p.1 p.2 ^ sx))‖ₑ
        = ENNReal.ofReal (K * Real.exp (-(gap * mixedBracket p.1 p.2 ^ sx))) :=
    fun p => Real.enorm_eq_ofReal (mul_nonneg hK (Real.exp_pos _).le)
  have hcalc : (∫⁻ p : CoeffIndex d d,
      ‖K * Real.exp (-(gap * mixedBracket p.1 p.2 ^ sx))‖ₑ ∂(coeffMeasure d d))
      = ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (K * Real.exp (-(gap * mixedBracket k η ^ sx))) := by
    rw [lintegral_congr henorm]
    exact lintegral_coeffMeasure_eq_tsum_lintegral hmeas.ennreal_ofReal.aemeasurable
  rw [hcalc]
  exact lt_top_iff_ne_top.mpr
    (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) hK hgap hs)

/-- **The window-uniform majorant of the frequency-wise derivative.**

    | ∂_s[Ψ_{r,λ(s),s}²‖h(s)‖²] |  ≤  K·e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}} ,

whenever `λ(s) ≤ μ < λ₀` and both `h s` and the vector field carry a Gevrey envelope at radius
`λ₀`, the **same** exponent `P.s` as the weight, and constant `G`. `K` is bound **outside** `h`,
`F`, `s`, `k` and `η` — which is exactly what Mathlib's domination slot needs and what a per-time
bound could not give.

Three factors, in the order the module docstring lists them: `|λ̇| ≤ a·δ` (`abs_deriv_lam_le`, no
window), the moving radius beaten by the fixed `μ`
(`LandauDamping.sobolevGevreyWeight_mono_lam`), and the same-exponent class-uniform workhorse at
the two orders `r + P.s/2` (squared form, margin `(λ₀−μ)/2`) and `r` (linear form, margin
`(λ₀−μ)/4`, used twice and recombined).

Regime: every `d`, every real `r`, every real `μ < λ₀` (**no sign condition on `μ`**), every real
`G`.

Faithfulness: exact (helper; no source label). -/
theorem exists_bound_gevEnergyDeriv (P : LDParameters d) (r : ℝ) {mu lam' G : ℝ}
    (hgap : mu < lam') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : ℝ → MixedCoeffField d d) (F : MixedCoeffField d d) (s : ℝ),
      lam P s ≤ mu → GevBound lam' P.s G (h s) → GevBound lam' P.s G F →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        |gevEnergyDeriv P r h F s k η|
          ≤ K * Real.exp (-((lam' - mu) / 2 * mixedBracket k η ^ P.s)) := by
  obtain ⟨K1, hK10, hK1⟩ :=
    exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P (r := r + P.s / 2) hgap G
  obtain ⟨K2, hK20, hK2⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P (r := r) hgap G
  have had : (0 : ℝ) ≤ P.a * P.delta := mul_nonneg P.ha_lo.le P.hdelta.le
  refine ⟨2 * (P.a * P.delta) * K1 + 2 * (K2 * K2), by positivity, ?_⟩
  intro h F s hlams hgh hgF k η
  set E : ℝ := Real.exp (-((lam' - mu) / 2 * mixedBracket k η ^ P.s)) with hEdef
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hEhalf : Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s))
      * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)) = E := by
    rw [hEdef, ← Real.exp_add]
    congr 1
    ring
  -- the two weight monotonicities
  have hmono1 : sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η
      ≤ sobolevGevreyWeight (r + P.s / 2) mu P.s k η :=
    sobolevGevreyWeight_mono_lam hlams (r + P.s / 2) P.s k η
  have hmono2 : sobolevGevreyWeight r (lam P s) P.s k η
      ≤ sobolevGevreyWeight r mu P.s k η :=
    sobolevGevreyWeight_mono_lam hlams r P.s k η
  have hw1nn : (0 : ℝ) ≤ sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η :=
    (sobolevGevreyWeight_pos _ _ _ k η).le
  have hw2nn : (0 : ℝ) ≤ sobolevGevreyWeight r (lam P s) P.s k η :=
    (sobolevGevreyWeight_pos _ _ _ k η).le
  -- the dissipation-order summand
  have hT1 : |2 * deriv (lam P) s
        * sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2|
      ≤ 2 * (P.a * P.delta) * K1 * E := by
    have hsq : sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2
        ≤ sobolevGevreyWeight (r + P.s / 2) mu P.s k η ^ 2 * ‖h s k η‖ ^ 2 := by
      have := pow_le_pow_left₀ hw1nn hmono1 2
      nlinarith [sq_nonneg ‖h s k η‖]
    have hb : sobolevGevreyWeight (r + P.s / 2) mu P.s k η ^ 2 * ‖h s k η‖ ^ 2 ≤ K1 * E :=
      hK1 (h s) hgh k η
    have hnn : (0 : ℝ) ≤ sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2
        * ‖h s k η‖ ^ 2 := by positivity
    have habs : |2 * deriv (lam P) s
          * sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2|
        = 2 * |deriv (lam P) s|
          * (sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2) := by
      rw [show (2 : ℝ) * deriv (lam P) s
            * sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2
          = (2 * deriv (lam P) s)
            * (sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2) from by
        ring, abs_mul, abs_of_nonneg hnn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [habs]
    have hd := abs_deriv_lam_le P s
    have hdnn : (0 : ℝ) ≤ |deriv (lam P) s| := abs_nonneg _
    nlinarith [hb, hsq, hnn, hK10, hE0.le]
  -- the energy-order summand
  have hT2 : |2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
        * ((starRingEnd ℂ) (h s k η) * F k η).re|
      ≤ 2 * (K2 * K2) * E := by
    have hre : |((starRingEnd ℂ) (h s k η) * F k η).re| ≤ ‖h s k η‖ * ‖F k η‖ := by
      calc |((starRingEnd ℂ) (h s k η) * F k η).re|
          ≤ ‖(starRingEnd ℂ) (h s k η) * F k η‖ := Complex.abs_re_le_norm _
        _ = ‖h s k η‖ * ‖F k η‖ := by rw [norm_mul, Complex.norm_conj]
    have hb1 : sobolevGevreyWeight r mu P.s k η * ‖h s k η‖
        ≤ K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)) := hK2 (h s) hgh k η
    have hb2 : sobolevGevreyWeight r mu P.s k η * ‖F k η‖
        ≤ K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)) := hK2 F hgF k η
    have hs1 : sobolevGevreyWeight r (lam P s) P.s k η * ‖h s k η‖
        ≤ K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)) := by
      refine le_trans ?_ hb1
      exact mul_le_mul_of_nonneg_right hmono2 (norm_nonneg _)
    have hs2 : sobolevGevreyWeight r (lam P s) P.s k η * ‖F k η‖
        ≤ K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)) := by
      refine le_trans ?_ hb2
      exact mul_le_mul_of_nonneg_right hmono2 (norm_nonneg _)
    have hprod : (sobolevGevreyWeight r (lam P s) P.s k η * ‖h s k η‖)
          * (sobolevGevreyWeight r (lam P s) P.s k η * ‖F k η‖)
        ≤ (K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)))
          * (K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s))) :=
      mul_le_mul hs1 hs2 (mul_nonneg hw2nn (norm_nonneg _))
        (mul_nonneg hK20 (Real.exp_pos _).le)
    have hrhs : (K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s)))
        * (K2 * Real.exp (-((lam' - mu) / 4 * mixedBracket k η ^ P.s))) = K2 * K2 * E := by
      rw [← hEhalf]; ring
    have habs : |2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
          * ((starRingEnd ℂ) (h s k η) * F k η).re|
        = 2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
          * |((starRingEnd ℂ) (h s k η) * F k η).re| := by
      rw [show (2 : ℝ) * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
            * ((starRingEnd ℂ) (h s k η) * F k η).re
          = (2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2)
            * ((starRingEnd ℂ) (h s k η) * F k η).re from by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2)]
    rw [habs, hrhs] at *
    nlinarith [hre, hprod, hw2nn, norm_nonneg (h s k η), norm_nonneg (F k η),
      sq_nonneg (sobolevGevreyWeight r (lam P s) P.s k η)]
  calc |gevEnergyDeriv P r h F s k η|
      ≤ |2 * deriv (lam P) s
            * sobolevGevreyWeight (r + P.s / 2) (lam P s) P.s k η ^ 2 * ‖h s k η‖ ^ 2|
          + |2 * sobolevGevreyWeight r (lam P s) P.s k η ^ 2
            * ((starRingEnd ℂ) (h s k η) * F k η).re| := by
        rw [gevEnergyDeriv]; exact abs_add_le _ _
    _ ≤ 2 * (P.a * P.delta) * K1 * E + 2 * (K2 * K2) * E := add_le_add hT1 hT2
    _ = (2 * (P.a * P.delta) * K1 + 2 * (K2 * K2)) * E := by ring

/-! ## The vector field's measurability, from the pointwise derivative -/

/-- **A pointwise `HasDerivAt` family whose members are a.e.-strongly measurable has an
a.e.-strongly measurable derivative.** The derivative is the `atTop` limit of the slopes at
`s_n = t + 1/(n+1)`, each of which is a scalar multiple of a difference of measurable fields, and
`MeasureTheory.aestronglyMeasurable_of_tendsto_ae` closes it.

This is what keeps the engine free of a measurability hypothesis on `Limit.regProfileRhs`, which
nothing in the tree proves and which `RegProfileSolution` does not carry.

Regime: every `d`, every real `t`. Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_of_slope {h : ℝ → MixedCoeffField d d}
    {Fval : MixedCoeffField d d} {t : ℝ}
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable (mixedCoeffUncurry (h s)) (coeffMeasure d d))
    (hderiv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun σ => h σ k η) (Fval k η) t) :
    AEStronglyMeasurable (mixedCoeffUncurry Fval) (coeffMeasure d d) := by
  have hupos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    positivity
  set u : ℕ → ℝ := fun n => t + 1 / (n + 1 : ℝ) with hudef
  have hune : ∀ n : ℕ, u n ≠ t := by
    intro n hn
    have hp := hupos n
    have : t + 1 / (n + 1 : ℝ) = t := hn
    linarith
  have hutend : Filter.Tendsto u Filter.atTop (nhdsWithin t {t}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n => hune n)
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ => t + 1 / (n + 1 : ℝ)) Filter.atTop (nhds (t + 0)) :=
      tendsto_const_nhds.add h1
    rw [add_zero] at h2
    exact h2
  -- the slopes are measurable
  have hslope : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : CoeffIndex d d => (u n - t)⁻¹ •
        (mixedCoeffUncurry (h (u n)) p - mixedCoeffUncurry (h t) p)) (coeffMeasure d d) := by
    intro n
    exact ((hmeas (u n)).sub (hmeas t)).const_smul ((u n - t)⁻¹ : ℝ)
  refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop) hslope ?_
  refine Filter.Eventually.of_forall fun p => ?_
  exact (hasDerivAt_iff_tendsto_slope.mp (hderiv p.1 p.2)).comp hutend

/-! ## The two measurability/`L²` companions of the Gevrey weight -/

/-- The Gevrey-weighted squared modulus is a.e.-strongly measurable on `coeffMeasure d d` whenever
the field is. The Gevrey twin of the fixed-weight helper inside `Limit/CauchyRepair/Energy.lean`,
which is `private` there and so cannot be cited.

Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_sobolevGevreyWeight_mul_norm_sq (P : LDParameters d) (q mu : ℝ)
    (a : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)) :
    AEStronglyMeasurable
      (fun p : CoeffIndex d d => (sobolevGevreyWeight q mu P.s p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
  have h1 : AEStronglyMeasurable
      (fun p : CoeffIndex d d => sobolevGevreyWeight q mu P.s p.1 p.2 * ‖a p.1 p.2‖)
      (coeffMeasure d d) :=
    (measurable_weight_uncurry
      (fun k => measurable_sobolevGevreyWeight q mu P.s k)).aestronglyMeasurable.mul hm.norm
  have h2 : (fun p : CoeffIndex d d => (sobolevGevreyWeight q mu P.s p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      = fun p : CoeffIndex d d => (sobolevGevreyWeight q mu P.s p.1 p.2 * ‖a p.1 p.2‖)
          * (sobolevGevreyWeight q mu P.s p.1 p.2 * ‖a p.1 p.2‖) := by
    funext p; ring
  rw [h2]
  exact h1.mul h1

/-- **The Gevrey weight moves from the field into the functional.** The `Limit.gevreyMul` twin of
`Limit.weightedCoeffSq_zero_sobolevMulCoeff`, and what turns a Gevrey envelope into `L²`-membership
of the *weighted* field, which is the only form `Limit.coeffPairing_eq_inner` consumes.

Faithfulness: exact (helper; no source label). -/
theorem weightedCoeffSq_zero_gevreyMul (P : LDParameters d) (t r : ℝ)
    (u : MixedCoeffField d d) :
    weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry (gevreyMul P t r u))
      = weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry u) := by
  rw [weightedCoeffSq, weightedCoeffSq]
  refine tsum_congr fun k => lintegral_congr fun η => ?_
  have hnorm : ‖mixedCoeffUncurry (gevreyMul P t r u) (k, η)‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s k η) * ‖u k η‖ₑ := by
    rw [mixedCoeffUncurry_apply, gevreyMul, weightMulCoeff_apply, enorm_mul,
      Nonlinear.enorm_ofReal_of_nonneg (sobolevGevreyWeight_nonneg r (lam P t) P.s k η)]
  rw [hnorm, sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_pow, one_mul,
    mixedCoeffUncurry_apply, mul_pow]

/-- **`L²`-membership of the Gevrey-weighted field, from a Gevrey envelope.** The composition of
the previous lemma with item C1 at a free order
(`Limit.weightedCoeffSq_ne_top_of_gevBound_order`) and the `L²` bridge
`Limit.memLp_two_of_weightedCoeffSq_zero_ne_top`.

Regime: every `d`, every real `r`, every real `t`, every `λ' > lam P t` — the **radius** gap the
same-exponent finiteness lemma spends in place of the pinned form's exponent gap — every real `G`.

Faithfulness: exact (helper; no source label). -/
theorem memLp_two_gevreyMul_of_gevBound (P : LDParameters d) (t r : ℝ) {lam' G : ℝ}
    (hgap : lam P t < lam') {u : MixedCoeffField d d}
    (hm : AEStronglyMeasurable (mixedCoeffUncurry u) (coeffMeasure d d))
    (hg : GevBound lam' P.s G u) :
    MemLp (mixedCoeffUncurry (gevreyMul P t r u)) 2 (coeffMeasure d d) := by
  have hmw : AEStronglyMeasurable (mixedCoeffUncurry (gevreyMul P t r u)) (coeffMeasure d d) := by
    have hofReal : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        ((sobolevGevreyWeight r (lam P t) P.s p.1 p.2 : ℝ) : ℂ)) (coeffMeasure d d) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (measurable_weight_uncurry
          (fun k => measurable_sobolevGevreyWeight r (lam P t) P.s k)).aestronglyMeasurable)
    exact hofReal.mul hm
  refine memLp_two_of_weightedCoeffSq_zero_ne_top hmw ?_
  rw [weightedCoeffSq_zero_gevreyMul]
  exact weightedCoeffSq_ne_top_of_gevBound_sameExponent P (r := r) hgap hg

/-! ## The engine -/

/-- **P22 item D4's analytic engine — the Gevrey coefficient square is differentiable in time at a
moving radius, and its derivative is the dissipation plus twice the real pairing:**

    d/ds 𝓜_{Ψ_{r,λ(s),s}}(a(s))  |_{s=t}
      = 2λ̇(t)·𝓜_{Ψ_{r+P.s/2,λ(t),s}}(a(t))  +  2·Re⟪Ψ_{r,λ(t),s}a(t), Ψ_{r,λ(t),s}∂_t a(t)⟫ .

**Everything about the moving radius is in the first summand**, and its Sobolev order is
`r + P.s/2`, which at `r = P.sigma + 1` is `LandauDamping.dissD`'s own order — so at the energy
order this identity *is* `eq:P09-identity`, one multi-index at a time.

Route: `Limit.weightedCoeffSq_toReal_eq_integral_sqNorm` turns the left-hand side into a Bochner
integral against `coeffMeasure d d` **at every time of the window** (that lemma is unconditional, so
no per-time finiteness is needed); Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates there, its pointwise slot
discharged by `Limit.hasDerivAt_sq_sobolevGevreyWeight_mul_norm` and its domination slot by
`Limit.exists_bound_gevEnergyDeriv`; and the limit is read back as the two displayed terms, the
first by the same bridge and the second by `ContinuousLinearMap.integral_comp_comm Complex.reCLM`
through `CylinderFourier.integral_coeffMeasure_eq_tsum_integral`.

## The hypotheses, and which are genuinely about the solution

`hmeas` is `RegProfileSolution.hmeas`. `hderiv` is `RegProfileSolution.heqn`. `hlamle` is
monotonicity of `LandauDamping.lam` (`lam_le_lam_zero` at `μ := lam P 0` on the forward half-line).
The two Gevrey envelopes `hgev`/`hgevF` are the real input: the first is the solution's own
(`Limit.gevBound_momentOf_glue_graded`, through P22 Layer A), the second is the **vector field's**
(`Limit.gevBound_regProfileRhs`), which is derived from the solution's *polynomial* envelope and so
adds no Gevrey fixed point. **No measurability of the vector field is assumed** — see
`Limit.aestronglyMeasurable_of_slope`.

Interval and regime: a single real base time `t` with a radius `rad > 0`, on the **open** window
`Set.Ioo (t − rad) (t + rad)`; **no sign condition on `t`**. Every `d`, every real `r`, every `μ`
dominating `lam P` on the window and strictly below the envelope's radius `λ'`, every real `G`.

Faithfulness: weaker: the source differentiates `𝖰` under `∑_α ∑_k ∫ dη` in one line; the Lean
statement carries the window-uniform Gevrey envelopes on the solution *and* on the vector field that
make the interchange legitimate, because Mathlib's dominated differentiation needs an integrable
majorant and a `tsum` of `lintegral`s has none for free. -/
theorem weightedCoeffSq_toReal_hasDerivAt_of_gevBound (P : LDParameters d) (r : ℝ)
    {h Fs : ℝ → MixedCoeffField d d} {t rad mu lam' G : ℝ}
    (hrad : 0 < rad) (hgap : mu < lam')
    (hlamle : ∀ s ∈ Set.Ioo (t - rad) (t + rad), lam P s ≤ mu)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable (mixedCoeffUncurry (h s)) (coeffMeasure d d))
    (hgev : ∀ s ∈ Set.Ioo (t - rad) (t + rad), GevBound lam' P.s G (h s))
    (hgevF : ∀ s ∈ Set.Ioo (t - rad) (t + rad), GevBound lam' P.s G (Fs s))
    (hderiv : ∀ s ∈ Set.Ioo (t - rad) (t + rad), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)), HasDerivAt (fun σ => h σ k η) (Fs s k η) s) :
    HasDerivAt (fun s => (weightedCoeffSq (sobolevGevreyWeight r (lam P s) P.s)
        (mixedCoeffUncurry (h s))).toReal)
      (2 * deriv (lam P) t
          * (weightedCoeffSq (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s)
              (mixedCoeffUncurry (h t))).toReal
        + 2 * (coeffPairing (gevreyMul P t r (h t)) (gevreyMul P t r (Fs t))).re) t := by
  classical
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have htI : t ∈ Set.Ioo (t - rad) (t + rad) := ⟨by linarith, by linarith⟩
  -- Step 1: the functional is a Bochner integral at **every** time of the window
  have hsq : ∀ σ : ℝ, (weightedCoeffSq (sobolevGevreyWeight r (lam P σ) P.s)
        (mixedCoeffUncurry (h σ))).toReal
      = ∫ p : CoeffIndex d d,
          (sobolevGevreyWeight r (lam P σ) P.s p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2
          ∂(coeffMeasure d d) := fun σ =>
    weightedCoeffSq_toReal_eq_integral_sqNorm (sobolevGevreyWeight r (lam P σ) P.s)
      (fun k => measurable_sobolevGevreyWeight r (lam P σ) P.s k)
      (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le) (h σ) (hmeas σ)
  -- Step 2: the majorant
  obtain ⟨K, hK0, hK⟩ := exists_bound_gevEnergyDeriv P r (G := G) hgap
  have hbint : Integrable
      (fun p : CoeffIndex d d => K * Real.exp (-((lam' - mu) / 2 * mixedBracket p.1 p.2 ^ P.s)))
      (coeffMeasure d d) :=
    integrable_const_mul_exp_neg_mixedBracket_rpow hK0 (by linarith) hs0
  -- Step 3: Mathlib's slots
  have hFmeasEv : ∀ᶠ σ in nhds t, AEStronglyMeasurable
      (fun p : CoeffIndex d d =>
        (sobolevGevreyWeight r (lam P σ) P.s p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
      (coeffMeasure d d) :=
    Filter.Eventually.of_forall fun σ =>
      aestronglyMeasurable_sobolevGevreyWeight_mul_norm_sq P r (lam P σ) (h σ) (hmeas σ)
  obtain ⟨K1, hK10, hK1⟩ :=
    exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P (r := r) (mu := mu) hgap G
  have hFI : Integrable
      (fun p : CoeffIndex d d =>
        (sobolevGevreyWeight r (lam P t) P.s p.1 p.2 * ‖h t p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
    refine Integrable.mono'
      (integrable_const_mul_exp_neg_mixedBracket_rpow (K := K1) (gap := (lam' - mu) / 2)
        (sx := P.s) hK10 (by linarith) hs0)
      (aestronglyMeasurable_sobolevGevreyWeight_mul_norm_sq P r (lam P t) (h t) (hmeas t))
      (Filter.Eventually.of_forall fun p => ?_)
    have hmono : sobolevGevreyWeight r (lam P t) P.s p.1 p.2
        ≤ sobolevGevreyWeight r mu P.s p.1 p.2 :=
      sobolevGevreyWeight_mono_lam (hlamle t htI) r P.s p.1 p.2
    have hnn : (0 : ℝ) ≤ sobolevGevreyWeight r (lam P t) P.s p.1 p.2 * ‖h t p.1 p.2‖ :=
      mul_nonneg (sobolevGevreyWeight_pos _ _ _ p.1 p.2).le (norm_nonneg _)
    have hstep : (sobolevGevreyWeight r (lam P t) P.s p.1 p.2 * ‖h t p.1 p.2‖) ^ 2
        ≤ sobolevGevreyWeight r mu P.s p.1 p.2 ^ 2 * ‖h t p.1 p.2‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)) 2
    have hb := hK1 (h t) (hgev t htI) p.1 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hF'meas : AEStronglyMeasurable
      (fun p : CoeffIndex d d => gevEnergyDeriv P r h (Fs t) t p.1 p.2) (coeffMeasure d d) := by
    have hFm : AEStronglyMeasurable (mixedCoeffUncurry (Fs t)) (coeffMeasure d d) :=
      aestronglyMeasurable_of_slope hmeas (hderiv t htI)
    have hA : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        2 * deriv (lam P) t
          * sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2 ^ 2
          * ‖h t p.1 p.2‖ ^ 2) (coeffMeasure d d) := by
      have h1 : AEStronglyMeasurable (fun p : CoeffIndex d d =>
          sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2 ^ 2) (coeffMeasure d d) :=
        ((measurable_weight_uncurry
          (fun k => measurable_sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s k)).pow_const
            2).aestronglyMeasurable
      have hnorm : AEStronglyMeasurable
          (fun p : CoeffIndex d d => ‖h t p.1 p.2‖) (coeffMeasure d d) := (hmeas t).norm
      have hnormsq : AEStronglyMeasurable
          (fun p : CoeffIndex d d => ‖h t p.1 p.2‖ ^ 2) (coeffMeasure d d) := by
        refine (hnorm.mul hnorm).congr (Filter.Eventually.of_forall fun p => ?_)
        simp only [Pi.mul_apply]
        ring
      exact (h1.const_mul (2 * deriv (lam P) t)).mul hnormsq
    have hB : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        2 * sobolevGevreyWeight r (lam P t) P.s p.1 p.2 ^ 2
          * ((starRingEnd ℂ) (h t p.1 p.2) * Fs t p.1 p.2).re) (coeffMeasure d d) := by
      have h1 : AEStronglyMeasurable (fun p : CoeffIndex d d =>
          2 * sobolevGevreyWeight r (lam P t) P.s p.1 p.2 ^ 2) (coeffMeasure d d) :=
        (((measurable_weight_uncurry
          (fun k => measurable_sobolevGevreyWeight r (lam P t) P.s k)).pow_const
            2).const_mul 2).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : CoeffIndex d d =>
          ((starRingEnd ℂ) (h t p.1 p.2) * Fs t p.1 p.2).re) (coeffMeasure d d) :=
        Complex.continuous_re.comp_aestronglyMeasurable ((hmeas t).star.mul hFm)
      exact h1.mul h2
    exact hA.add hB
  have hbound : ∀ᵐ p ∂(coeffMeasure d d), ∀ x ∈ Set.Ioo (t - rad) (t + rad),
      ‖gevEnergyDeriv P r h (Fs x) x p.1 p.2‖
        ≤ K * Real.exp (-((lam' - mu) / 2 * mixedBracket p.1 p.2 ^ P.s)) := by
    refine Filter.Eventually.of_forall fun p x hx => ?_
    rw [Real.norm_eq_abs]
    exact hK h (Fs x) x (hlamle x hx) (hgev x hx) (hgevF x hx) p.1 p.2
  have hdiff : ∀ᵐ p ∂(coeffMeasure d d), ∀ x ∈ Set.Ioo (t - rad) (t + rad),
      HasDerivAt (fun σ => (sobolevGevreyWeight r (lam P σ) P.s p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
        (gevEnergyDeriv P r h (Fs x) x p.1 p.2) x :=
    Filter.Eventually.of_forall fun p x hx =>
      hasDerivAt_sq_sobolevGevreyWeight_mul_norm P r h (Fs x) p.1 p.2 (hderiv x hx p.1 p.2)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (σ : ℝ) (p : CoeffIndex d d) =>
      (sobolevGevreyWeight r (lam P σ) P.s p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
    (F' := fun (σ : ℝ) (p : CoeffIndex d d) => gevEnergyDeriv P r h (Fs σ) σ p.1 p.2)
    (bound := fun p : CoeffIndex d d =>
      K * Real.exp (-((lam' - mu) / 2 * mixedBracket p.1 p.2 ^ P.s)))
    (x₀ := t) (s := Set.Ioo (t - rad) (t + rad)) (μ := coeffMeasure d d)
    (isOpen_Ioo.mem_nhds htI) hFmeasEv hFI hF'meas hbound hbint hdiff
  -- Step 4: read the limit back
  have hpair : (∫ p : CoeffIndex d d, gevEnergyDeriv P r h (Fs t) t p.1 p.2
      ∂(coeffMeasure d d))
      = 2 * deriv (lam P) t
          * (weightedCoeffSq (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s)
              (mixedCoeffUncurry (h t))).toReal
        + 2 * (coeffPairing (gevreyMul P t r (h t)) (gevreyMul P t r (Fs t))).re := by
    have hFm : AEStronglyMeasurable (mixedCoeffUncurry (Fs t)) (coeffMeasure d d) :=
      aestronglyMeasurable_of_slope hmeas (hderiv t htI)
    -- the two `L²` memberships
    have hMa : MemLp (mixedCoeffUncurry (gevreyMul P t r (h t))) 2 (coeffMeasure d d) :=
      memLp_two_gevreyMul_of_gevBound P t r (lt_of_le_of_lt (hlamle t htI) hgap)
        (hmeas t) (hgev t htI)
    have hMb : MemLp (mixedCoeffUncurry (gevreyMul P t r (Fs t))) 2 (coeffMeasure d d) :=
      memLp_two_gevreyMul_of_gevBound P t r (lt_of_le_of_lt (hlamle t htI) hgap)
        hFm (hgevF t htI)
    have hZint : Integrable (fun p : CoeffIndex d d =>
        (starRingEnd ℂ) (mixedCoeffUncurry (gevreyMul P t r (h t)) p)
          * mixedCoeffUncurry (gevreyMul P t r (Fs t)) p) (coeffMeasure d d) :=
      MemLp.integrable_mul hMa.star hMb
    have hreint : Integrable (fun p : CoeffIndex d d =>
        ((starRingEnd ℂ) (mixedCoeffUncurry (gevreyMul P t r (h t)) p)
          * mixedCoeffUncurry (gevreyMul P t r (Fs t)) p).re) (coeffMeasure d d) :=
      hZint.re
    -- the dissipation-order half
    have hDI : Integrable (fun p : CoeffIndex d d =>
        (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2 * ‖h t p.1 p.2‖) ^ 2)
        (coeffMeasure d d) := by
      obtain ⟨K2, hK20, hK2⟩ := exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P
        (r := r + P.s / 2) (mu := mu) hgap G
      refine Integrable.mono'
        (integrable_const_mul_exp_neg_mixedBracket_rpow (K := K2) (gap := (lam' - mu) / 2)
          (sx := P.s) hK20 (by linarith) hs0)
        (aestronglyMeasurable_sobolevGevreyWeight_mul_norm_sq P (r + P.s / 2) (lam P t)
          (h t) (hmeas t))
        (Filter.Eventually.of_forall fun p => ?_)
      have hmono : sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2
          ≤ sobolevGevreyWeight (r + P.s / 2) mu P.s p.1 p.2 :=
        sobolevGevreyWeight_mono_lam (hlamle t htI) (r + P.s / 2) P.s p.1 p.2
      have hnn : (0 : ℝ) ≤ sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2
          * ‖h t p.1 p.2‖ :=
        mul_nonneg (sobolevGevreyWeight_pos _ _ _ p.1 p.2).le (norm_nonneg _)
      have hstep : (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2
            * ‖h t p.1 p.2‖) ^ 2
          ≤ sobolevGevreyWeight (r + P.s / 2) mu P.s p.1 p.2 ^ 2 * ‖h t p.1 p.2‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)) 2
      have hb := hK2 (h t) (hgev t htI) p.1 p.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    -- the integrand splits
    have hfun : (fun p : CoeffIndex d d => gevEnergyDeriv P r h (Fs t) t p.1 p.2)
        = fun p : CoeffIndex d d =>
          (2 * deriv (lam P) t)
            * (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2 * ‖h t p.1 p.2‖) ^ 2
          + 2 * ((starRingEnd ℂ) (mixedCoeffUncurry (gevreyMul P t r (h t)) p)
              * mixedCoeffUncurry (gevreyMul P t r (Fs t)) p).re := by
      funext p
      have h1 : mixedCoeffUncurry (gevreyMul P t r (h t)) p
          = ((sobolevGevreyWeight r (lam P t) P.s p.1 p.2 : ℝ) : ℂ) * h t p.1 p.2 := rfl
      have h2 : mixedCoeffUncurry (gevreyMul P t r (Fs t)) p
          = ((sobolevGevreyWeight r (lam P t) P.s p.1 p.2 : ℝ) : ℂ) * Fs t p.1 p.2 := rfl
      rw [gevEnergyDeriv, h1, h2]
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have hsqD : (weightedCoeffSq (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s)
          (mixedCoeffUncurry (h t))).toReal
        = ∫ p : CoeffIndex d d,
            (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s p.1 p.2 * ‖h t p.1 p.2‖) ^ 2
            ∂(coeffMeasure d d) :=
      weightedCoeffSq_toReal_eq_integral_sqNorm (sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s)
        (fun k => measurable_sobolevGevreyWeight (r + P.s / 2) (lam P t) P.s k)
        (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le) (h t) (hmeas t)
    have hpairEq : (∫ p : CoeffIndex d d,
          (starRingEnd ℂ) (mixedCoeffUncurry (gevreyMul P t r (h t)) p)
            * mixedCoeffUncurry (gevreyMul P t r (Fs t)) p ∂(coeffMeasure d d))
        = coeffPairing (gevreyMul P t r (h t)) (gevreyMul P t r (Fs t)) :=
      integral_coeffMeasure_eq_tsum_integral _ hZint
    have hre : (∫ p : CoeffIndex d d,
          ((starRingEnd ℂ) (mixedCoeffUncurry (gevreyMul P t r (h t)) p)
            * mixedCoeffUncurry (gevreyMul P t r (Fs t)) p).re ∂(coeffMeasure d d))
        = (coeffPairing (gevreyMul P t r (h t)) (gevreyMul P t r (Fs t))).re := by
      rw [← hpairEq]
      simpa using ContinuousLinearMap.integral_comp_comm Complex.reCLM hZint
    rw [hfun, integral_add (hDI.const_mul _) (hreint.const_mul 2), integral_const_mul,
      integral_const_mul, ← hsqD, hre]
  have hgoal : HasDerivAt (fun s => ∫ p : CoeffIndex d d,
      (sobolevGevreyWeight r (lam P s) P.s p.1 p.2 * ‖h s p.1 p.2‖) ^ 2 ∂(coeffMeasure d d))
      (∫ p : CoeffIndex d d, gevEnergyDeriv P r h (Fs t) t p.1 p.2 ∂(coeffMeasure d d)) t :=
    hmain.2
  rw [hpair] at hgoal
  refine hgoal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
  exact hsq σ

end

end Limit

end LandauDamping
