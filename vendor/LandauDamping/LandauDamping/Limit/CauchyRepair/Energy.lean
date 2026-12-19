import LandauDamping.Limit.CauchyRepair.Pairing
import LandauDamping.Limit.Classes
import AnalysisBase.FunctionalAnalysis.AbstractODE.HilbertEnergyIdentity

/-!
# P15a Layer H-C — the energy identity and the Grönwall engine

The step the source performs silently, in the sentence "multiply by `⟨∇⟩^{q_0}` and pair against
`⟨∇⟩^{q_0}w`": from the **pointwise** time derivative of a coefficient field at a frozen frequency
`(k, η)` to the derivative of the **field-level** squared `X_low` norm the Grönwall runs on.

## Why this is not free, and what is proved here instead of assumed

Every `HasDerivAt` in `Limit/Profile/` is pointwise in `(k, η)` — `UnregProfileSolution.heqn`,
`unreg_diff_hasDerivAt` — deliberately, because the shifted arguments `η − t·ℓ` of a shear are null
sets for an `L^p`-based coefficient (`Nonlinear.IsDtCoeff`'s docstring). The Grönwall is field
level. `AnalysisBase.AbstractODE.normSq_hasDerivAt` does **not** bridge the two: it needs an
`L²`-valued curve, which no pointwise family supplies. The missing step is differentiation under
`∑'_k ∫ dη`.

That step is carried out here rather than assumed (blueprint `GATE-H1(β)`). The route is **not** a
bespoke interchange: `weightedCoeffSq` is a `lintegral` against `coeffMeasure d d = count ⊗ volume`,
so `weightedCoeffSq_toReal_eq_integral_sqNorm` makes the squared norm a single Bochner integral, and
Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates it on that one measure
space. `AbstractODE.normSq_hasDerivAt` is then applied at `𝕜 = ℂ`, `H = ℂ` — the frozen fibre *is*
a curve in `ℂ`, which is the one place that lemma legitimately enters this packet.

The price is one integrable dominating function for the frequency-wise energy derivative on a
neighbourhood of `t`. That is a genuine side condition of the same species as the `hFubini`/`hint`
hypotheses the landed `Limit/Profile/Mild.lean` and `Volterra.lean` already carry — not the
conclusion in disguise — and it discharges at `h ≡ 0`.

## Where convention (i)'s cost is paid, exactly once

`Limit/Classes.lean` carries `xlowNorm` as a **sum of norms**, where the source's `X_low` is a
root-sum-of-squares. The Grönwall must run on a *square*, so the two are related here — and only
here — by `sqXlow_le_sq_xlowNorm` and `xlowNorm_le_card_mul_sqXlow`, whose gap is the factor
`√#{α : |α| ≤ ⌊m⌋}`. **Crossing that gap twice in one chain silently squares the card factor**; no
declaration below crosses it a second time.

## Interval and regime

Items 35–36 are at a single real time `t` with a radius `r > 0` around it; items 37–38 are
time-free; item 39 runs on the horizon `[0, T]` and needs `0 ≤ C`, `0 ≤ R`. Every `d`, every real
Sobolev order.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: the differentiation step of `thm:P15a-uniqueness`'s
proof (no label of its own — the source performs it in one sentence) and `eq:P15-cauchy-concl`'s
Grönwall. `_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-C, items 35–39. Register
entries `MATH-P15a-energy-fieldlevel` (closed by this module), `MATH-P09-frozen` (narrowed),
`MATH-coeffmeasure-fibrewise`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Two measurability helpers

Both are the product-measure (`coeffMeasure d d = count ⊗ volume`) forms that this module's Bochner
integrals consume; the fibrewise forms the blueprint displays have no bridge to them in either
repository (`MATH-coeffmeasure-fibrewise`). -/

/-- The weighted squared modulus of a coefficient field is a.e.-strongly measurable on
`coeffMeasure d d` whenever the field is and the weight is fibrewise measurable. -/
private theorem aestronglyMeasurable_weight_mul_norm_sq (W : MixedWeight d d)
    (hW : ∀ k : LatticeVec d, Measurable (W k)) (a : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)) :
    AEStronglyMeasurable (fun p : CoeffIndex d d => (W p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
  have h1 : AEStronglyMeasurable
      (fun p : CoeffIndex d d => W p.1 p.2 * ‖a p.1 p.2‖) (coeffMeasure d d) :=
    (measurable_weight_uncurry hW).aestronglyMeasurable.mul hm.norm
  have h2 : (fun p : CoeffIndex d d => (W p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      = fun p : CoeffIndex d d => (W p.1 p.2 * ‖a p.1 p.2‖) * (W p.1 p.2 * ‖a p.1 p.2‖) := by
    funext p; ring
  rw [h2]
  exact h1.mul h1

/-- The Sobolev-rescaled field `⟨∇⟩^{q}a` lies in `L²(coeffMeasure d d)` exactly when the weighted
coefficient square at order `q` is finite: the two are the same lower integral. -/
private theorem memLp_sobolevMulCoeff (q : ℝ) (a : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤) :
    MemLp (mixedCoeffUncurry (sobolevMulCoeff q a)) 2 (coeffMeasure d d) := by
  have hofReal : AEStronglyMeasurable
      (fun p : CoeffIndex d d => ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ)) (coeffMeasure d d) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_weight_uncurry (measurable_sobolevWeight q)).aestronglyMeasurable
  have hmul : AEStronglyMeasurable (mixedCoeffUncurry (sobolevMulCoeff q a))
      (coeffMeasure d d) := hofReal.mul hm
  refine memLp_coeffMeasure_of_tsum_lintegral_lt_top hmul ?_
  have heq : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖mixedCoeffUncurry (sobolevMulCoeff q a) (k, η)‖ₑ ^ 2)
        = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight q k η) ^ 2 * ‖mixedCoeffUncurry a (k, η)‖ₑ ^ 2 := by
    intro k
    refine lintegral_congr fun η => ?_
    rw [mixedCoeffUncurry_apply, sobolevMulCoeff_apply, enorm_mul,
      Nonlinear.enorm_ofReal_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) q),
      sobolevWeight_apply, mixedCoeffUncurry_apply, mul_pow]
  rw [tsum_congr heq]
  exact hfin

/-! ## Item 35 — the `lintegral`-to-Bochner bridge for `weightedCoeffSq` -/

/-- **The weighted coefficient square, as a Bochner integral against `coeffMeasure d d`.**

    (𝓜_W(a)).toReal = ∫ (W(k,η)·|â_k(η)|)² d(count ⊗ volume) .

This is the bridge that makes `weightedCoeffSq` visible to Mathlib's differentiation-under-the-
integral theorem at all: on the left is a `tsum` of lower Lebesgue integrals, on the right a single
Bochner integral on one measure space.

⚠ **Two divergences from the blueprint's displayed signature, both disclosed.**
* The blueprint states the measurability hypothesis fibrewise
  (`∀ k, AEStronglyMeasurable (a k) volume`); the landed form is
  `AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)`, which is what
  `weightedCoeffSq_eq_lintegral` consumes and what every landed `Limit/` carrier states
  (`UnregProfileSolution.hmeas`). No fibrewise-to-product bridge for `count ⊗ volume` exists in
  either repository; register entry `MATH-coeffmeasure-fibrewise`.
* The blueprint's finiteness hypothesis `hfin` is **dropped**: the identity is unconditional.
  `integral_eq_lintegral_of_nonneg_ae` needs no integrability, and on the infinite branch both
  sides are `0` (`ENNReal.toReal ⊤ = 0` on the left, the Bochner integral of a non-integrable
  function on the right). Dropping it matters downstream: `sq_sobolevNormQ_hasDerivAt` needs this
  identity at **every** time in a neighbourhood of `t`, and carries finiteness at `t` only.

Regime: every `d`, every measurable nonnegative weight, every coefficient field.
Faithfulness: exact (helper; no source label). -/
theorem weightedCoeffSq_toReal_eq_integral_sqNorm (W : MixedWeight d d)
    (hW : ∀ k : LatticeVec d, Measurable (W k))
    (hW0 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), 0 ≤ W k η)
    (a : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)) :
    (weightedCoeffSq W (mixedCoeffUncurry a)).toReal
      = ∫ p : CoeffIndex d d, (W p.1 p.2 * ‖a p.1 p.2‖) ^ 2 ∂(coeffMeasure d d) := by
  have hms : AEStronglyMeasurable
      (fun p : CoeffIndex d d => (W p.1 p.2 * ‖a p.1 p.2‖) ^ 2) (coeffMeasure d d) :=
    aestronglyMeasurable_weight_mul_norm_sq W hW a hmeas
  have hnn : (0 : CoeffIndex d d → ℝ)
      ≤ᵐ[coeffMeasure d d] fun p : CoeffIndex d d => (W p.1 p.2 * ‖a p.1 p.2‖) ^ 2 :=
    Filter.Eventually.of_forall fun p => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hms]
  congr 1
  rw [weightedCoeffSq_eq_lintegral hW hmeas]
  refine lintegral_congr fun p => ?_
  have hnorm : ENNReal.ofReal ‖a p.1 p.2‖ = ‖mixedCoeffUncurry a p‖ₑ :=
    ofReal_norm_eq_enorm _
  rw [ENNReal.ofReal_pow (mul_nonneg (hW0 p.1 p.2) (norm_nonneg _)),
    ENNReal.ofReal_mul (hW0 p.1 p.2), hnorm, mul_pow]

/-! ## Item 36 — the energy identity, by dominated differentiation -/

/-- **The frequency-wise energy derivative**, `2·W(k,η)²·Re(conj(ĥ_k(η))·F̂_k(η))`.

The pointwise derivative of `s ↦ (W(k,η)·|ĥ(s,k,η)|)²` when `∂_s ĥ(s,k,η) = F̂_k(η)`, by
`AbstractODE.normSq_hasDerivAt` at `H = ℂ`. Named so that the integrable-domination hypothesis of
`sq_sobolevNormQ_hasDerivAt` can be stated against it. -/
def energyDeriv (q : ℝ) (h : ℝ → MixedCoeffField d d) (F : MixedCoeffField d d) (s : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * sobolevWeight q k η ^ 2 * ((starRingEnd ℂ) (h s k η) * F k η).re

theorem energyDeriv_apply (q : ℝ) (h : ℝ → MixedCoeffField d d) (F : MixedCoeffField d d)
    (s : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    energyDeriv q h F s k η
      = 2 * sobolevWeight q k η ^ 2 * ((starRingEnd ℂ) (h s k η) * F k η).re := rfl

/-- **`GATE-H1(β)` — the pointwise-to-field-level energy identity.**

    d/ds ‖h(s)‖²_{H^{q}}  |_{s=t}  =  2 Re ⟪⟨∇⟩^{q}h(t), ⟨∇⟩^{q}F⟫ ,

with `F = ∂_s h(t)` in the pointwise sense and `⟪·,·⟫` the coefficient pairing of
`CauchyRepair/Pairing.lean`.

Route: item 35 turns the left-hand side into a Bochner integral against `coeffMeasure d d`;
Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates it there, its
pointwise-derivative slot discharged by `AbstractODE.normSq_hasDerivAt` **at `𝕜 = ℂ`, `H = ℂ`**
(the frozen fibre is a curve in `ℂ` — this is the only legitimate use of that lemma in this
packet); the limit is the pairing by item 35 again, `Complex.reCLM` crossing the integral by
`ContinuousLinearMap.integral_comp_comm`.

⚠ **Divergences from the blueprint's displayed signature, both disclosed.**
* The blueprint's `hpt` binder is redundant with `hderiv` and is dropped, as the blueprint itself
  instructs.
* The blueprint carries one `hderiv` (at `t` only) plus one `hlocderiv` naming the derivative of
  the *weighted square* at every nearby `s` as `energyDeriv q h F s k η` — i.e. with the derivative
  `F` **frozen at `t`**, which is false for any `h` that is not affine and would make the
  hypothesis unsatisfiable for the intended consumer. The landed form asks instead for a local
  derivative family `Fs` with `Fs t = F` (`hderiv` below, on the whole interval), which is exactly
  what `unreg_diff_hasDerivAt` supplies at every time, and *derives* the weighted-square derivative
  from it. This is a repair of the hypothesis, not a weakening of the conclusion.

The dominating function `G` is the honest side condition: the interchange of `∂_t` with
`∑'_k ∫ dη` is the analytic fact `MATH-P09-frozen` records and is not free. It discharges at
`h ≡ 0` (take `G = 0`).

Regime: a single real `t`, a radius `r > 0`, every real `q`, every `d`.

Faithfulness: weaker: the source differentiates `‖h(t)‖²_{X_low}` without comment; the Lean
statement carries an integrable dominating function for the frequency-wise energy derivative on a
neighbourhood of `t`, plus finiteness and product-measure measurability of both fields, because the
interchange of `∂_t` with `∑'_k ∫ dη` is not free. -/
theorem sq_sobolevNormQ_hasDerivAt (q : ℝ) (h : ℝ → MixedCoeffField d d)
    (F : MixedCoeffField d d) (Fs : ℝ → MixedCoeffField d d) {t r : ℝ} (hr : 0 < r)
    (hFt : Fs t = F)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable (mixedCoeffUncurry (h s)) (coeffMeasure d d))
    (hFmeas : AEStronglyMeasurable (mixedCoeffUncurry F) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (h t)) ≠ ⊤)
    (hFfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry F) ≠ ⊤)
    (hderiv : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)), HasDerivAt (fun σ => h σ k η) (Fs s k η) s)
    (G : CoeffIndex d d → ℝ) (hG : Integrable G (coeffMeasure d d))
    (hdom : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ p : CoeffIndex d d,
      |energyDeriv q h (Fs s) s p.1 p.2| ≤ G p) :
    HasDerivAt (fun s => sobolevNormQ q (mixedCoeffUncurry (h s)) ^ 2)
      (2 * (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F)).re) t := by
  classical
  have ht0 : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  -- Step 1 (item 35): the squared norm is a Bochner integral against `coeffMeasure d d`
  have hsq : ∀ σ : ℝ, sobolevNormQ q (mixedCoeffUncurry (h σ)) ^ 2
      = ∫ p : CoeffIndex d d, (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2
          ∂(coeffMeasure d d) := by
    intro σ
    rw [sobolevNormQ, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact weightedCoeffSq_toReal_eq_integral_sqNorm (sobolevWeight q) (measurable_sobolevWeight q)
      (fun k η => (sobolevWeight_pos q k η).le) (h σ) (hmeas σ)
  -- Step 2: the hypotheses of Mathlib's dominated differentiation
  have hFmeasEv : ∀ᶠ σ in nhds t, AEStronglyMeasurable
      (fun p : CoeffIndex d d => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
      (coeffMeasure d d) :=
    Filter.Eventually.of_forall fun σ =>
      aestronglyMeasurable_weight_mul_norm_sq (sobolevWeight q) (measurable_sobolevWeight q)
        (h σ) (hmeas σ)
  have hFI : Integrable
      (fun p : CoeffIndex d d => (sobolevWeight q p.1 p.2 * ‖h t p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
    refine ⟨aestronglyMeasurable_weight_mul_norm_sq (sobolevWeight q)
      (measurable_sobolevWeight q) (h t) (hmeas t), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ p : CoeffIndex d d,
        ‖(sobolevWeight q p.1 p.2 * ‖h t p.1 p.2‖) ^ 2‖ₑ
          = ENNReal.ofReal (sobolevWeight q p.1 p.2) ^ 2
              * ‖mixedCoeffUncurry (h t) p‖ₑ ^ 2 := by
      intro p
      have hnorm : ENNReal.ofReal ‖h t p.1 p.2‖ = ‖mixedCoeffUncurry (h t) p‖ₑ :=
        ofReal_norm_eq_enorm _
      rw [Real.enorm_eq_ofReal (sq_nonneg _),
        ENNReal.ofReal_pow
          (mul_nonneg (sobolevWeight_pos q p.1 p.2).le (norm_nonneg _)),
        ENNReal.ofReal_mul (sobolevWeight_pos q p.1 p.2).le, hnorm, mul_pow]
    calc ∫⁻ p : CoeffIndex d d, ‖(sobolevWeight q p.1 p.2 * ‖h t p.1 p.2‖) ^ 2‖ₑ
            ∂(coeffMeasure d d)
        = ∫⁻ p : CoeffIndex d d, ENNReal.ofReal (sobolevWeight q p.1 p.2) ^ 2
            * ‖mixedCoeffUncurry (h t) p‖ₑ ^ 2 ∂(coeffMeasure d d) := lintegral_congr heq
      _ = weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (h t)) :=
          (weightedCoeffSq_eq_lintegral (measurable_sobolevWeight q) (hmeas t)).symm
      _ < ⊤ := lt_top_iff_ne_top.mpr hfin
  have hF'meas : AEStronglyMeasurable
      (fun p : CoeffIndex d d => energyDeriv q h (Fs t) t p.1 p.2) (coeffMeasure d d) := by
    have hc : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        (starRingEnd ℂ) (h t p.1 p.2) * F p.1 p.2) (coeffMeasure d d) :=
      (hmeas t).star.mul hFmeas
    have hre : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        ((starRingEnd ℂ) (h t p.1 p.2) * F p.1 p.2).re) (coeffMeasure d d) :=
      Complex.continuous_re.comp_aestronglyMeasurable hc
    have hw : AEStronglyMeasurable
        (fun p : CoeffIndex d d => 2 * sobolevWeight q p.1 p.2 ^ 2) (coeffMeasure d d) :=
      (((measurable_weight_uncurry (measurable_sobolevWeight q)).pow_const
        2).const_mul 2).aestronglyMeasurable
    have hfun : (fun p : CoeffIndex d d => energyDeriv q h (Fs t) t p.1 p.2)
        = fun p : CoeffIndex d d => (2 * sobolevWeight q p.1 p.2 ^ 2)
            * ((starRingEnd ℂ) (h t p.1 p.2) * F p.1 p.2).re := by
      funext p
      rw [hFt, energyDeriv]
    rw [hfun]
    exact hw.mul hre
  have hbound : ∀ᵐ p ∂(coeffMeasure d d), ∀ x ∈ Set.Ioo (t - r) (t + r),
      ‖energyDeriv q h (Fs x) x p.1 p.2‖ ≤ G p :=
    Filter.Eventually.of_forall fun p x hx => by
      rw [Real.norm_eq_abs]; exact hdom x hx p
  have hdiff : ∀ᵐ p ∂(coeffMeasure d d), ∀ x ∈ Set.Ioo (t - r) (t + r),
      HasDerivAt (fun σ => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
        (energyDeriv q h (Fs x) x p.1 p.2) x := by
    refine Filter.Eventually.of_forall fun p x hx => ?_
    have hd : HasDerivAt (fun σ => h σ p.1 p.2) (Fs x p.1 p.2) x := hderiv x hx p.1 p.2
    have hn : HasDerivAt (fun σ => ‖h σ p.1 p.2‖ ^ 2)
        (2 * RCLike.re (inner ℂ (h x p.1 p.2) (Fs x p.1 p.2))) x :=
      AbstractODE.normSq_hasDerivAt (𝕜 := ℂ) hd
    have hfun : (fun σ => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
        = fun σ => sobolevWeight q p.1 p.2 ^ 2 * ‖h σ p.1 p.2‖ ^ 2 := by
      funext σ; ring
    have hvaleq : sobolevWeight q p.1 p.2 ^ 2
          * (2 * RCLike.re (inner ℂ (h x p.1 p.2) (Fs x p.1 p.2)))
        = energyDeriv q h (Fs x) x p.1 p.2 := by
      simp only [energyDeriv, RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hfun, ← hvaleq]
    exact HasDerivAt.const_mul (sobolevWeight q p.1 p.2 ^ 2) hn
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (σ : ℝ) (p : CoeffIndex d d) => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
    (F' := fun (σ : ℝ) (p : CoeffIndex d d) => energyDeriv q h (Fs σ) σ p.1 p.2)
    (bound := G) (x₀ := t) (s := Set.Ioo (t - r) (t + r)) (μ := coeffMeasure d d)
    (isOpen_Ioo.mem_nhds ht0) hFmeasEv hFI hF'meas hbound hG hdiff
  -- Step 3: the limit is twice the real part of the pairing
  have hA : MemLp (mixedCoeffUncurry (sobolevMulCoeff q (h t))) 2 (coeffMeasure d d) :=
    memLp_sobolevMulCoeff q (h t) (hmeas t) hfin
  have hB : MemLp (mixedCoeffUncurry (sobolevMulCoeff q F)) 2 (coeffMeasure d d) :=
    memLp_sobolevMulCoeff q F hFmeas hFfin
  have hZint : Integrable (fun p : CoeffIndex d d =>
      (starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
        * mixedCoeffUncurry (sobolevMulCoeff q F) p) (coeffMeasure d d) :=
    MemLp.integrable_mul hA.star hB
  have hpairEq : (∫ p : CoeffIndex d d,
        (starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
          * mixedCoeffUncurry (sobolevMulCoeff q F) p ∂(coeffMeasure d d))
      = coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F) :=
    integral_coeffMeasure_eq_tsum_integral _ hZint
  have hre : (∫ p : CoeffIndex d d,
        ((starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
          * mixedCoeffUncurry (sobolevMulCoeff q F) p).re ∂(coeffMeasure d d))
      = (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F)).re := by
    rw [← hpairEq]
    simpa using ContinuousLinearMap.integral_comp_comm Complex.reCLM hZint
  have hval : (∫ p : CoeffIndex d d, energyDeriv q h (Fs t) t p.1 p.2 ∂(coeffMeasure d d))
      = 2 * (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F)).re := by
    have hpt : ∀ p : CoeffIndex d d, energyDeriv q h (Fs t) t p.1 p.2
        = 2 * ((starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
            * mixedCoeffUncurry (sobolevMulCoeff q F) p).re := by
      intro p
      have h1 : mixedCoeffUncurry (sobolevMulCoeff q (h t)) p
          = ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ) * h t p.1 p.2 := rfl
      have h2 : mixedCoeffUncurry (sobolevMulCoeff q F) p
          = ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ) * F p.1 p.2 := rfl
      rw [hFt, energyDeriv, h1, h2, sobolevWeight_apply]
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hre]
  have hfuneq : (fun s => sobolevNormQ q (mixedCoeffUncurry (h s)) ^ 2)
      = fun s => ∫ p : CoeffIndex d d, (sobolevWeight q p.1 p.2 * ‖h s p.1 p.2‖) ^ 2
          ∂(coeffMeasure d d) := funext hsq
  rw [hfuneq, ← hval]
  exact hmain.2

/-! ## Item 37 — the identity, summed over the moment family -/

/-- **The energy identity at every multi-index, summed.** `HasDerivAt.sum` over
`multiIndexLeDeg d ⌊m⌋`: nothing analytic happens here, the `α`-sum being finite.

Faithfulness: exact. -/
theorem sq_xlowNorm_hasDerivAt (P : LDParameters d) (q0 : ℝ)
    (h : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (F : (Fin d → ℕ) → MixedCoeffField d d)
    {t : ℝ}
    (hα : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0 (mixedCoeffUncurry (h s α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 (h t α)) (sobolevMulCoeff q0 (F α))).re) t) :
    HasDerivAt (fun s => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (h s α)) ^ 2)
      (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing (sobolevMulCoeff q0 (h t α)) (sobolevMulCoeff q0 (F α))).re) t := by
  have hs := HasDerivAt.sum hα
  have hfun : (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        fun s => sobolevNormQ q0 (mixedCoeffUncurry (h s α)) ^ 2)
      = fun s => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (h s α)) ^ 2 := by
    funext s
    simp [Finset.sum_apply]
  rw [hfun] at hs
  exact hs

/-! ## Item 38 — the squared class, and the one place convention (i)'s gap is crossed -/

/-- **The squared `X_low` functional**, `∑_{|α| ≤ ⌊m⌋} ‖⟨∇⟩^{q_0}(v^α h)‖²_{L²}`.

This — not `xlowNorm ^ 2` — is what the Grönwall runs on, because it is the quantity whose time
derivative is a sum of pairings. Its relation to `xlowNorm` is the two comparisons below. -/
def sqXlow (P : LDParameters d) (q0 : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), sobolevNormQ q0 (mixedCoeffUncurry (a α)) ^ 2

theorem sqXlow_def (P : LDParameters d) (q0 : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) :
    sqXlow P q0 a
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (a α)) ^ 2 := rfl

theorem sqXlow_nonneg (P : LDParameters d) (q0 : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) :
    0 ≤ sqXlow P q0 a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **One half of convention (i)'s gap**: a sum of squares is at most the square of the sum, the
summands being nonnegative. No card factor in this direction. -/
theorem sqXlow_le_sq_xlowNorm (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) :
    sqXlow P q0 a ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) ^ 2 := by
  have hstep : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (a α)) ^ 2
        ≤ sobolevNormQ q0 (mixedCoeffUncurry (a α))
            * xlowNorm P q0 (fun β => mixedCoeffUncurry (a β)) := by
    intro α hα
    have hle : sobolevNormQ q0 (mixedCoeffUncurry (a α))
        ≤ xlowNorm P q0 (fun β => mixedCoeffUncurry (a β)) := by
      rw [xlowNorm_def]
      exact Finset.single_le_sum
        (f := fun β => sobolevNormQ q0 (mixedCoeffUncurry (a β)))
        (fun β _ => sobolevNormQ_nonneg q0 (mixedCoeffUncurry (a β))) hα
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hle (sobolevNormQ_nonneg q0 (mixedCoeffUncurry (a α)))
  calc sqXlow P q0 a
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (a α))
            * xlowNorm P q0 (fun β => mixedCoeffUncurry (a β)) :=
        Finset.sum_le_sum hstep
    _ = xlowNorm P q0 (fun β => mixedCoeffUncurry (a β)) ^ 2 := by
        rw [← Finset.sum_mul, ← xlowNorm_def, pow_two]

/-- **The other half of convention (i)'s gap**, and the only place in this packet where it is
crossed:

    ‖h‖_{X_low} ≤ √#{α : |α| ≤ ⌊m⌋} · √(sqXlow h) .

Finite-dimensional Cauchy–Schwarz between the constant vector `1` and the vector of norms.

Faithfulness: weaker: the source's `X_low` is a root-sum-of-squares and the landed `xlowNorm` is a
sum of norms (`Limit/Classes.lean`'s convention (i)), so the two differ by the factor
`√#{α : |α| ≤ ⌊m⌋}`, which appears in this packet's constants and in no source constant. **This is
where that cost is paid, once.** -/
theorem xlowNorm_le_card_mul_sqXlow (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (a α))
      ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
          * Real.sqrt (sqXlow P q0 a) := by
  have hcard : (0 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Nat.cast_nonneg _
  have hX0 : 0 ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) :=
    xlowNorm_nonneg P q0 _
  have hcs : xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) ^ 2
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * sqXlow P q0 a := by
    rw [xlowNorm_def, sqXlow_def]
    exact sq_sum_le_card_mul_sum_sq
  rw [← Real.sqrt_mul hcard (sqXlow P q0 a)]
  calc xlowNorm P q0 (fun α => mixedCoeffUncurry (a α))
      = Real.sqrt (xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) ^ 2) :=
        (Real.sqrt_sq hX0).symm
    _ ≤ Real.sqrt (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * sqXlow P q0 a) :=
        Real.sqrt_le_sqrt hcs

/-! ## Item 39 — the Grönwall engine -/

/-- **The Grönwall rate of the squared class**, `2·#{α : |α| ≤ ⌊m⌋}·C + 1`.

The `+1` is the Young absorption of the forcing term (`2√(N_α S)·R ≤ S + N_α R²` at `ε = 1`): it is
what makes the differential inequality **linear** in `S`, hence closable by Mathlib's
`le_gronwallBound_of_liminf_deriv_right_le`. -/
def cauchyGronRate (P : LDParameters d) (C : ℝ) : ℝ :=
  2 * ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * C + 1

theorem cauchyGronRate_def (P : LDParameters d) (C : ℝ) :
    cauchyGronRate P C = 2 * ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * C + 1 := rfl

theorem cauchyGronRate_pos (P : LDParameters d) {C : ℝ} (hC : 0 ≤ C) :
    0 < cauchyGronRate P C := by
  have hcard : (0 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Nat.cast_nonneg _
  rw [cauchyGronRate]
  positivity

/-- **The Grönwall engine of the Cauchy repair.**

Given the derivative of the squared class on the horizon and the quadratic-plus-forcing bound

    S'(t) ≤ 2‖h(t)‖_{X_low}·(C‖h(t)‖_{X_low} + R) ,

the squared class obeys `S(t) ≤ gronwallBound (S 0) (2N_αC + 1) (N_α R²) t` on `[0, T]`.

Route: `xlowNorm_le_card_mul_sqXlow` turns the right-hand side into
`2√(N_αS)(C√(N_αS) + R) ≤ 2N_αC·S + 2√(N_αS)R`; the Young absorption `2√(N_αS)R ≤ S + N_αR²`
(`estimate-lint`-checked at `ε = 1`) makes it the **linear** inequality `S' ≤ (2N_αC+1)S + N_αR²`,
and Mathlib's `le_gronwallBound_of_liminf_deriv_right_le` closes it — the same shape
`RegularizedVP/EnergyEstimates.lean` already uses in this repository.

⚠ The `#{α}` gap of item 38 is crossed **once**, here. Crossing it a second time in the same chain
would silently square the card factor.

Faithfulness: weaker: the source runs Grönwall on `‖h‖` and this runs it on `∑_α‖h_α‖²`, so the
rate carries the factor `2#{α}` and the forcing enters squared; the `estimate-lint` rule
`gronwall_forced_growth` is the source's step and this is that step after one Young absorption,
which is what makes it linear and therefore closable by Mathlib. -/
theorem sqXlow_le_gronwallBound (P : LDParameters d) {q0 T C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (Sd : ℝ → ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s => sqXlow P q0 (h s)) (Sd t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Sd t ≤ 2 * xlowNorm P q0 (fun α => mixedCoeffUncurry (h t α))
        * (C * xlowNorm P q0 (fun α => mixedCoeffUncurry (h t α)) + R)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, sqXlow P q0 (h t)
      ≤ gronwallBound (sqXlow P q0 (h 0)) (cauchyGronRate P C)
          (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2) t := by
  have hN0 : (0 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Nat.cast_nonneg _
  have hcont : ContinuousOn (fun s => sqXlow P q0 (h s)) (Set.Icc (0 : ℝ) T) := fun τ hτ =>
    ((hderiv τ hτ).continuousAt).continuousWithinAt
  -- the linear differential inequality, after one Young absorption
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) T,
      Sd τ ≤ cauchyGronRate P C * sqXlow P q0 (h τ)
        + ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2 := by
    intro τ hτ
    have hτIcc : τ ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self hτ
    have hS0 : 0 ≤ sqXlow P q0 (h τ) := sqXlow_nonneg P q0 (h τ)
    have hX0 : 0 ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (h τ α)) :=
      xlowNorm_nonneg P q0 _
    have hX : xlowNorm P q0 (fun α => mixedCoeffUncurry (h τ α))
        ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
            * Real.sqrt (sqXlow P q0 (h τ)) :=
      xlowNorm_le_card_mul_sqXlow P q0 (h τ)
    have hsqN : Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) ^ 2
        = ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Real.sq_sqrt hN0
    have hsqS : Real.sqrt (sqXlow P q0 (h τ)) ^ 2 = sqXlow P q0 (h τ) := Real.sq_sqrt hS0
    have hrN : 0 ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Real.sqrt_nonneg _
    have hrS : 0 ≤ Real.sqrt (sqXlow P q0 (h τ)) := Real.sqrt_nonneg _
    -- `X² ≤ N·S`
    have hXsq : xlowNorm P q0 (fun α => mixedCoeffUncurry (h τ α)) ^ 2
        ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * sqXlow P q0 (h τ) := by
      nlinarith [hX, hX0, hrN, hrS, hsqN, hsqS]
    -- Young at `ε = 1`: `2RX ≤ S + N·R²`
    have hyoung : 2 * R * xlowNorm P q0 (fun α => mixedCoeffUncurry (h τ α))
        ≤ sqXlow P q0 (h τ) + ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2 := by
      nlinarith [hX, hR, hrN, hrS, hsqN, hsqS,
        sq_nonneg (Real.sqrt (sqXlow P q0 (h τ))
          - R * Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ))]
    have hCX : C * xlowNorm P q0 (fun α => mixedCoeffUncurry (h τ α)) ^ 2
        ≤ C * (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * sqXlow P q0 (h τ)) :=
      mul_le_mul_of_nonneg_left hXsq hC
    have hb := hbd τ hτIcc
    rw [cauchyGronRate]
    nlinarith [hb, hCX, hyoung]
  have hgron : ∀ τ ∈ Set.Icc (0 : ℝ) T, sqXlow P q0 (h τ)
      ≤ gronwallBound (sqXlow P q0 (h 0)) (cauchyGronRate P C)
          (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2) (τ - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le hcont ?_ (le_refl _) hbound
    intro x hx _r hr
    exact ((hderiv x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt).liminf_right_slope_le hr
  intro τ hτ
  have hres := hgron τ hτ
  rwa [sub_zero] at hres

end

end Limit

end LandauDamping
