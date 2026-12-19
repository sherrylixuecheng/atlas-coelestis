import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient

/-!
# P07 slice 6 — the two calculus rules of the source's velocity Fourier transform

`IntakeTex/P07_energy_linear_background_pedantic.tex`, `lem:P07-calculus`.  Two rules:

* **(i)** `\widehat{∂_{v_j}φ}(ξ) = i ξ_j \hat φ(ξ)`, equivalently `\widehat{∇_vφ}(ξ) = iξ\hatφ(ξ)`;
* **(ii)** `\hat φ ∈ C^N` and `∂^β_ξ\hatφ(ξ) = (-i)^{|β|}\widehat{v^βφ}(ξ)`, equivalently
  `\widehat{v^βφ} = i^{|β|}∂^β_ξ\hatφ`.

## The convention, routed once

`def:P07-fourier` (second sentence) fixes the *velocity* transform as
`\hatφ(ξ) = ∫_{ℝ^d} e^{-iξ·v}φ(v)\,dv` — **no `2π` in the exponent**.  Mathlib's `𝓕`
(`Real.fourierIntegral`) uses `e^{-2πi⟪v,ξ⟫}`.  `AnalysisBase`'s audit finding **A1** records that
the two are related by a **dilation of the frequency variable**, not by a scalar, and supplies
`CylinderFourier.fourier_apply_inv_twoPi_smul` for the rescaling.  This module routes that
rescaling through exactly one definition, `srcFourier`, and never per-lemma: every statement below
is about `srcFourier`, whose defining equation `srcFourier φ ξ = 𝓕 φ ((2π)⁻¹ • ξ)` is the only
place `2π` appears.  `srcFourier_apply` is then the source's integral verbatim.

`rem:P07-signs` is load-bearing for rule (i) and is why the rescaling is centralized: a sign or
`2π` slip in (i) changes the homogeneity in `ξ`, hence the power of `⟨ξ⟩` in `eq:P07-Theta0`, hence
how many Gevrey norms of `f^0` the packet's conclusion requires.  Rule (i) is exact here: the
`(2π)⁻¹` from the dilation cancels the `2π` of Mathlib's `Real.fourier_fderiv` and the constant is
the source's clean `i`.  The same cancellation, at order `N`, is why rule (ii) carries the source's
clean `(-i)^N` (compare `AnalysisBase`'s Schwartz-only `etaDerivWord_srcFtCLM`).

## Scope of rule (ii) here

Rule (ii) is stated with Mathlib's `iteratedFDeriv ℝ N` on `EuclideanSpace ℝ (Fin d)`, evaluated on
a tuple of directions.  Two specializations are provided: an arbitrary tuple
(`calculus_deriv_fourier_apply`) and a *word* `j : Fin N → Fin d` of coordinate directions
(`calculus_deriv_fourier`), for which the velocity weight is the monomial `∏ i, v (j i)`.  A word
of length `N` is the source's `∂^β_ξ` for the multi-index `β` recording its coordinate
multiplicities; `calculus_deriv_fourier_multiIndex` states that form.  This repo's
`Base.CoordSobolev.iteratedCoordDerivX` is *not* used: it lives on `Geometry.X d = Fin d → ℝ` with
Mathlib's Pi sup norm, whereas the Fourier variable here is `EuclideanSpace ℝ (Fin d)` (ℓ²), and
bridging the two norms is more expensive than the multi-index bookkeeping it would save.

## Main results

* `srcFourier`, `srcFourier_eq_fourier`, `srcFourier_apply` — the convention, once.
* `calculus_fourier_fderiv`, `calculus_fourier_deriv` — `lem:P07-calculus`(i).
* `calculus_contDiff_srcFourier`, `calculus_deriv_fourier_apply`, `calculus_deriv_fourier`,
  `calculus_deriv_fourier_multiIndex`, `calculus_fourier_velocityMonomial` —
  `lem:P07-calculus`(ii).
-/

namespace LandauDamping.Background

open MeasureTheory
open scoped FourierTransform

/-! ## The source's velocity Fourier transform -/

/-- **`def:P07-fourier`, velocity leg.**  The source `.tex`'s *unnormalized* velocity Fourier
transform `\hatφ(ξ) = ∫ e^{-iξ·v}φ(v)\,dv`, realized as Mathlib's `𝓕` read at the dilated
frequency `(2π)⁻¹ξ` (audit finding **A1**: the two conventions differ by a dilation of the
frequency variable, not by a scalar).

Regime: every `d`, every codomain `E` that is a normed `ℂ`-space, every `φ` — this is a
definition, so no integrability is assumed; `𝓕` is `0` where the defining integral diverges. -/
noncomputable def srcFourier {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) : E :=
  𝓕 φ ((2 * Real.pi)⁻¹ • ξ)

/-- The defining equation of `srcFourier`: **the only place `2π` occurs in this module.** -/
theorem srcFourier_eq_fourier {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : EuclideanSpace ℝ (Fin d) → E) (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier φ ξ = 𝓕 φ ((2 * Real.pi)⁻¹ • ξ) :=
  rfl

/-- `srcFourier` as a composition, for rewriting under `iteratedFDeriv`. -/
theorem srcFourier_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : EuclideanSpace ℝ (Fin d) → E) :
    srcFourier φ = fun ξ : EuclideanSpace ℝ (Fin d) => 𝓕 φ ((2 * Real.pi)⁻¹ • ξ) :=
  rfl

/-- **`def:P07-fourier`'s velocity integral, verbatim**: `srcFourier φ ξ = ∫ e^{-i⟪v,ξ⟫}φ(v)dv`,
with **no constant**.  Regime: scalar-valued `φ`, every `ξ`; no integrability hypothesis (both
sides are `0` when the integrand is not integrable). -/
theorem srcFourier_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier φ ξ
      = ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * φ v :=
  CylinderFourier.fourier_apply_inv_twoPi_smul φ ξ

/-- `⟪v, e_j⟫ = v j` on `EuclideanSpace ℝ (Fin d)`: the coordinate functionals are the inner
products against the standard basis. -/
theorem inner_single_one {d : ℕ} (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    (inner ℝ v (EuclideanSpace.single j (1 : ℝ)) : ℝ) = v j := by
  simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) j (1 : ℝ) v

/-- A constant factor passes through `srcFourier`.  Unconditional: both sides are the same
Lebesgue integral, `0` when the integrand fails to be integrable. -/
theorem srcFourier_const_mul {d : ℕ} (c : ℂ) (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier (fun v => c * φ v) ξ = c * srcFourier φ ξ := by
  rw [srcFourier_apply, srcFourier_apply]
  calc ∫ v : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * (c * φ v)
      = ∫ v : EuclideanSpace ℝ (Fin d),
          c * (Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * φ v) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        ring
    _ = c * ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * φ v :=
        MeasureTheory.integral_const_mul c _

/-! ## `lem:P07-calculus`(i) — the transform of a derivative -/

/-- **`lem:P07-calculus`(i), full-gradient form.**  `\widehat{∇_vφ}(ξ) = iξ\hatφ(ξ)`, read as an
identity of the `ℝ`-linear functional `srcFourier (fderiv ℝ φ) ξ` tested against a direction `w`:

`srcFourier (fderiv ℝ φ) ξ w = i⟪ξ, w⟫ · srcFourier φ ξ`.

Regime: `φ` integrable, differentiable on all of `ℝ^d`, with integrable Fréchet derivative; every
`ξ` and every direction `w`.  **Disclosed weakening** (`lem:P07-calculus`(i)): Mathlib's hypothesis
is `Integrable φ ∧ Differentiable ℝ φ ∧ Integrable (fderiv ℝ φ)` rather than the tex's
`φ ∈ W^{1,1}(ℝ^d)`; the two coincide for `C^1` data but the `W^{1,1}`
(distributional-gradient) form is strictly more general and is not available in Mathlib.

The constant is the source's clean `i`, with no `2π`: see the module docstring and
`rem:P07-signs`. -/
theorem calculus_fourier_fderiv {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : Integrable φ) (hdiff : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ))
    (ξ w : EuclideanSpace ℝ (Fin d)) :
    srcFourier (fderiv ℝ φ) ξ w
      = Complex.I * ((inner ℝ ξ w : ℝ) : ℂ) * srcFourier φ ξ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact Real.pi_ne_zero
  have hscalar : (-(2 * (Real.pi : ℂ) * Complex.I))
      * ((-((2 * Real.pi)⁻¹ * (inner ℝ ξ w : ℝ)) : ℝ) : ℂ)
      = Complex.I * ((inner ℝ ξ w : ℝ) : ℂ) := by
    push_cast
    field_simp
  simp only [srcFourier_eq_fourier]
  rw [Real.fourier_fderiv hφ hdiff hφ', VectorFourier.fourierSMulRight_apply]
  -- `(-innerSL ℝ) x w` is `-(inner ℝ x w)` by `rfl`; `change` closes the instance gap that
  -- `rw` cannot key on (`AGENTS.md`, "a lemma stated over a general normed space").
  change -(2 * (Real.pi : ℂ) * Complex.I)
      • (-(inner ℝ ((2 * Real.pi)⁻¹ • ξ) w : ℝ)) • 𝓕 φ ((2 * Real.pi)⁻¹ • ξ)
    = Complex.I * ((inner ℝ ξ w : ℝ) : ℂ) * 𝓕 φ ((2 * Real.pi)⁻¹ • ξ)
  rw [real_inner_smul_left, Complex.real_smul, smul_eq_mul, ← mul_assoc, hscalar]

/-- **`lem:P07-calculus`(i), coordinate form** — the source's display:

`\widehat{∂_{v_j}φ}(ξ) = i ξ_j \hatφ(ξ)`,

with `∂_{v_j}φ = fun v => fderiv ℝ φ v e_j`.

Regime: `φ` integrable, differentiable on all of `ℝ^d`, with integrable Fréchet derivative; every
coordinate `j` and every `ξ`.  **Disclosed weakening** (`lem:P07-calculus`(i)): Mathlib's
hypothesis is `Integrable φ ∧ Differentiable ℝ φ ∧ Integrable (fderiv ℝ φ)` rather than the tex's
`φ ∈ W^{1,1}(ℝ^d)`; the two coincide for `C^1` data but the `W^{1,1}`
(distributional-gradient) form is strictly more general and is not available in Mathlib. -/
theorem calculus_fourier_deriv {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : Integrable φ) (hdiff : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ))
    (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier (fun v => fderiv ℝ φ v (EuclideanSpace.single j (1 : ℝ))) ξ
      = Complex.I * ((ξ j : ℝ) : ℂ) * srcFourier φ ξ := by
  have hswap : srcFourier (fun v => fderiv ℝ φ v (EuclideanSpace.single j (1 : ℝ))) ξ
      = srcFourier (fderiv ℝ φ) ξ (EuclideanSpace.single j (1 : ℝ)) :=
    (Real.fourier_continuousLinearMap_apply hφ').symm
  rw [hswap, calculus_fourier_fderiv φ hφ hdiff hφ' ξ (EuclideanSpace.single j (1 : ℝ)),
    inner_single_one]

/-! ## `lem:P07-calculus`(ii) — the derivatives of the transform -/

/-- **`lem:P07-calculus`(ii), smoothness clause**: `\hatφ ∈ C^N(ℝ^d)`.

Regime: every `N`, every `ξ`.  **Disclosed weakening** (`lem:P07-calculus`(ii)): Mathlib's
hypothesis is `∀ n ≤ N, Integrable (fun v => ‖v‖^n * ‖φ v‖)` rather than the single
`⟨v⟩^N φ ∈ L¹`; the two are equivalent but the equivalence is not in the library and is not
proved here. -/
theorem calculus_contDiff_srcFourier {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ n : ℕ, n ≤ N → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ n * ‖φ v‖)) :
    ContDiff ℝ (N : ℕ∞) (srcFourier φ) := by
  have h1 : ContDiff ℝ (N : ℕ∞) (𝓕 φ) :=
    Real.contDiff_fourier fun n hn => hφ n (by exact_mod_cast hn)
  exact h1.comp (contDiff_const_smul ((2 * Real.pi)⁻¹ : ℝ))

/-- **`lem:P07-calculus`(ii), tested against an arbitrary tuple of directions.**  For every
`m : Fin N → ℝ^d`,

`D^N(\hatφ)(ξ)[m_1,…,m_N] = (-i)^N · \widehat{(∏ᵢ⟪v, m_i⟫)φ}(ξ)`,

which is the source's `∂^β_ξ\hatφ = (-i)^{|β|}\widehat{v^βφ}` before the directions are
specialized to coordinate axes.

Regime: every `N`, every `ξ`, every tuple `m`.  **Disclosed weakening**
(`lem:P07-calculus`(ii)): Mathlib's hypothesis is
`∀ n ≤ N, Integrable (fun v => ‖v‖^n * ‖φ v‖)` rather than the single `⟨v⟩^N φ ∈ L¹`; the two are
equivalent but the equivalence is not in the library and is not proved here.  The measurability
hypothesis `hmeas` is implied by the tex's `⟨v⟩^Nφ ∈ L¹` and is required by Mathlib's
`Real.iteratedFDeriv_fourier`. -/
theorem calculus_deriv_fourier_apply {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ n : ℕ, n ≤ N → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ n * ‖φ v‖))
    (hmeas : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin N → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ N (srcFourier φ) ξ m
      = (-Complex.I) ^ N
          * srcFourier (fun v => (∏ i, ((inner ℝ v (m i) : ℝ) : ℂ)) * φ v) ξ := by
  have hN : ∀ n : ℕ, (n : ℕ∞) ≤ (N : ℕ∞) →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ n * ‖φ v‖) :=
    fun n hn => hφ n (by exact_mod_cast hn)
  have hcd : ContDiff ℝ (N : ℕ∞) (𝓕 φ) := Real.contDiff_fourier hN
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      VectorFourier.fourierPowSMulRight (innerSL ℝ) φ v N) :=
    VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hφ N le_rfl) hmeas
  have hpt : (fun v : EuclideanSpace ℝ (Fin d) =>
        VectorFourier.fourierPowSMulRight (innerSL ℝ) φ v N m)
      = fun v : EuclideanSpace ℝ (Fin d) =>
        (-(2 * (Real.pi : ℂ) * Complex.I)) ^ N
          * ((∏ i, ((inner ℝ v (m i) : ℝ) : ℂ)) * φ v) := by
    funext v
    rw [VectorFourier.fourierPowSMulRight_apply]
    -- `innerSL ℝ v (m i)` is `inner ℝ v (m i)` by `rfl`; `change` closes the instance gap.
    change (-(2 * (Real.pi : ℂ) * Complex.I)) ^ N • (∏ i, (inner ℝ v (m i) : ℝ)) • φ v
      = (-(2 * (Real.pi : ℂ) * Complex.I)) ^ N
          * ((∏ i, ((inner ℝ v (m i) : ℝ) : ℂ)) * φ v)
    rw [Complex.real_smul, Complex.ofReal_prod, smul_eq_mul]
  have hpow : (((2 * Real.pi)⁻¹ ^ N : ℝ) : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I)) ^ N
      = (-Complex.I) ^ N := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact Real.pi_ne_zero
    rw [Complex.ofReal_pow, ← mul_pow]
    congr 1
    push_cast
    field_simp
  calc iteratedFDeriv ℝ N (srcFourier φ) ξ m
      = ((2 * Real.pi)⁻¹ ^ N : ℝ) • iteratedFDeriv ℝ N (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ) m := by
        conv_lhs =>
          rw [srcFourier_def,
            congrFun (iteratedFDeriv_comp_const_smul ((2 * Real.pi)⁻¹ : ℝ) hcd) ξ]
        rfl
    _ = ((2 * Real.pi)⁻¹ ^ N : ℝ) • ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ N
          * srcFourier (fun v => (∏ i, ((inner ℝ v (m i) : ℝ) : ℂ)) * φ v) ξ) := by
        rw [Real.iteratedFDeriv_fourier hN hmeas (le_refl (N : ℕ∞)),
          Real.fourier_continuousMultilinearMap_apply hint, hpt, ← srcFourier_eq_fourier,
          srcFourier_const_mul]
    _ = (-Complex.I) ^ N
          * srcFourier (fun v => (∏ i, ((inner ℝ v (m i) : ℝ) : ℂ)) * φ v) ξ := by
        rw [Complex.real_smul, ← mul_assoc, hpow]

/-- **`lem:P07-calculus`(ii), word form** — the source's display for a word
`j : Fin N → Fin d` of coordinate derivatives:

`∂_{ξ_{j_1}}⋯∂_{ξ_{j_N}}\hatφ(ξ) = (-i)^N\widehat{v_{j_1}⋯v_{j_N}φ}(ξ)`.

Regime: every `N`, every word `j`, every `ξ`.  **Disclosed weakening**
(`lem:P07-calculus`(ii)): Mathlib's hypothesis is
`∀ n ≤ N, Integrable (fun v => ‖v‖^n * ‖φ v‖)` rather than the single `⟨v⟩^N φ ∈ L¹`; the two are
equivalent but the equivalence is not in the library and is not proved here. -/
theorem calculus_deriv_fourier {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ n : ℕ, n ≤ N → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ n * ‖φ v‖))
    (hmeas : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin N → Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ N (srcFourier φ) ξ
        (fun i => EuclideanSpace.single (j i) (1 : ℝ))
      = (-Complex.I) ^ N * srcFourier (fun v => (∏ i, ((v (j i) : ℝ) : ℂ)) * φ v) ξ := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) =>
        (∏ i, ((inner ℝ v (EuclideanSpace.single (j i) (1 : ℝ)) : ℝ) : ℂ)) * φ v)
      = fun v : EuclideanSpace ℝ (Fin d) => (∏ i, ((v (j i) : ℝ) : ℂ)) * φ v := by
    funext v
    simp only [inner_single_one]
  rw [calculus_deriv_fourier_apply φ hφ hmeas ξ
    (fun i => EuclideanSpace.single (j i) (1 : ℝ)), hfun]

/-- The velocity monomial of a word is the multi-index monomial of its coordinate
multiplicities: `∏_{i<N} v_{j_i} = ∏_k v_k^{#\{i : j_i = k\}}`. -/
theorem prod_word_eq_prod_pow_card {d N : ℕ} (j : Fin N → Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∏ i, ((v (j i) : ℝ) : ℂ))
      = ∏ k, ((v k : ℝ) : ℂ) ^ (Finset.univ.filter fun i => j i = k).card := by
  rw [← Finset.prod_fiberwise' Finset.univ j fun k => ((v k : ℝ) : ℂ)]
  exact Finset.prod_congr rfl fun k _ => Finset.prod_const _

/-- **`lem:P07-calculus`(ii), multi-index form.**  For the multi-index `β` recording the coordinate
multiplicities of a word `j` of length `N` (so `|β| = N`),

`∂^β_ξ\hatφ(ξ) = (-i)^{|β|}\widehat{v^βφ}(ξ)`,

with `∂^β_ξ` spelled as `iteratedFDeriv ℝ N` tested on the word's directions and
`v^β = ∏_k v_k^{β_k}`.  Every multi-index of total degree `N` arises this way.

Regime: every `N`, every word `j`, every `ξ`.  **Disclosed weakening**
(`lem:P07-calculus`(ii)): Mathlib's hypothesis is
`∀ n ≤ N, Integrable (fun v => ‖v‖^n * ‖φ v‖)` rather than the single `⟨v⟩^N φ ∈ L¹`; the two are
equivalent but the equivalence is not in the library and is not proved here. -/
theorem calculus_deriv_fourier_multiIndex {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ n : ℕ, n ≤ N → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ n * ‖φ v‖))
    (hmeas : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin N → Fin d) (β : Fin d → ℕ)
    (hβ : ∀ k, (Finset.univ.filter fun i => j i = k).card = β k)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ N (srcFourier φ) ξ
        (fun i => EuclideanSpace.single (j i) (1 : ℝ))
      = (-Complex.I) ^ N * srcFourier (fun v => (∏ k, ((v k : ℝ) : ℂ) ^ β k) * φ v) ξ := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) => (∏ i, ((v (j i) : ℝ) : ℂ)) * φ v)
      = fun v : EuclideanSpace ℝ (Fin d) => (∏ k, ((v k : ℝ) : ℂ) ^ β k) * φ v := by
    funext v
    rw [prod_word_eq_prod_pow_card j v]
    simp only [hβ]
  rw [calculus_deriv_fourier φ hφ hmeas j ξ, hfun]

/-- **`lem:P07-calculus`(ii), the "equivalently" direction**:
`\widehat{v^βφ} = i^{|β|}∂^β_ξ\hatφ`, in the word spelling of
`calculus_deriv_fourier`.

Regime: every `N`, every word `j`, every `ξ`.  **Disclosed weakening**
(`lem:P07-calculus`(ii)): Mathlib's hypothesis is
`∀ n ≤ N, Integrable (fun v => ‖v‖^n * ‖φ v‖)` rather than the single `⟨v⟩^N φ ∈ L¹`; the two are
equivalent but the equivalence is not in the library and is not proved here. -/
theorem calculus_fourier_velocityMonomial {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ n : ℕ, n ≤ N → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ n * ‖φ v‖))
    (hmeas : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin N → Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier (fun v => (∏ i, ((v (j i) : ℝ) : ℂ)) * φ v) ξ
      = Complex.I ^ N
          * iteratedFDeriv ℝ N (srcFourier φ) ξ
              (fun i => EuclideanSpace.single (j i) (1 : ℝ)) := by
  have hI : Complex.I ^ N * (-Complex.I) ^ N = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [calculus_deriv_fourier φ hφ hmeas j ξ, ← mul_assoc, hI, one_mul]

end LandauDamping.Background
