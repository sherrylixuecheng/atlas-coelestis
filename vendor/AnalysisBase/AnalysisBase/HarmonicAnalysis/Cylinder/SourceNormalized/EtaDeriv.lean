import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Words

/-!
# `η`-derivative / velocity-monomial duality, and the no-commutator bridge

Blueprint items 25.10–25.21 — tex B **Def 10** (`𝓓_m`), tex B **Thm 3** (exact `η`-derivative /
velocity-monomial duality), tex B **Cor 1** (finite velocity-moment equivalence) and tex B
**Thm 5** (the no-commutator derivative bridge).

## Why tex B Thm 3 is nearly free, and where the `(2π)`s go

Mathlib ships `SchwartzMap.lineDerivOp_fourier_eq`, which is tex B Thm 3's **first-order case**
for its own `e^{-2πi⟪v,η⟫}` convention, with the constant `-(2πi)`.  Composing it with the chain
rule through the `(2π)⁻¹`-frequency dilation
(`SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv`) contributes a factor `(2π)⁻¹`, and

`(2π)⁻¹ · (-(2πi)) = -i`

**exactly** — which is why the source's constant is the clean `(-i)^{|α|}` (`lineDerivOp_srcFtCLM`,
`etaDerivWord_srcFtCLM`).  That cancellation happens *only* in the source-normalized convention:
it is the payoff of blueprint item 24.  The `(2π)^n` reappears the moment one integrates in `η`
(`integral_norm_sq_etaDerivWord_srcFtCLM`), and combines with the position bridge's `(2π)^{-d}`
into tex B's `(2π)^{n-d}` (`tsum_integral_etaDerivWord_srcCoeff`, a **`zpow`**).

## Design decisions carried in from the blueprint

* **Fork `F7-A` — words, not multi-indices** (weakening (k)).  `etaDerivWord j` is Mathlib's
  iterated line derivative `∂^{wordDir j}`; no new derivative machinery and no
  derivative-commutation lemma is defined.  See `SourceNormalized/Words.lean`.
* **Design 2 — per-`k` Schwartz coefficient families** (weakening (m)).  tex B's "sufficiently
  regular and rapidly decaying in `v`" is `SchwartzPositionCoeff F b`: every position Fourier
  coefficient of `F` is a.e. a Schwartz function of the velocity.  Where a physical `L²` function
  on the other side is needed (`v^j f ∈ L²`, `A · f̂ = ĝ_A`), the statements carry a
  realization-shaped hypothesis — the packet's own tex B Def 12 pattern (weakening (n)).

## Deviations from the blueprint's literal signatures (disclosed)

* `positionCoeff_velocityMul` (item 25.18) is stated **without** the blueprint's
  `hφ : Measurable φ`: the hypothesis turns out to be unnecessary, since `mFourierCoeff` sees only
  a.e.-classes.  A dropped hypothesis is a strengthening.
* Items 25.20/25.21 carry the family of realizations `Gw : ∀ N, (Fin N → Fin n) → CylinderL2 d n`
  with `hGw` binding only for `N ≤ m` — the blueprint's "`hG` for every word of length `≤ m`",
  spelled out.
* Item 25.21's conclusion adds the clause certifying that the Schwartz family really *is* `A · f̂`
  (per `k`, a.e. in `η`), so that the theorem visibly makes no Leibniz expansion.

## Main declarations

* `etaDerivWord` (25.10) — tex B **Def 9**'s `∂_η^α`, word form; `srcFtCLM` (25.11) — tex B
  **Def 2**'s velocity leg, with `srcFtCLM_apply` (25.12) the source's integral verbatim.
* `coordMulCLM`, `wordMulCLM` (25.13) — the source's `v^α f`.
* **`etaDerivWord_srcFtCLM` (25.14)** — tex B **Thm 3**; `lineDerivOp_srcFtCLM` its first-order
  case, where the `(2π)`s cancel.
* `integral_norm_sq_etaDerivWord_srcFtCLM` (25.15) — tex B Thm 3's "consequently" clause per mode.
* `etaSobolevSq` (25.16) — tex B **Def 10**; `SchwartzPositionCoeff` (25.17) with
  `srcCoeff_eq_srcFtCLM_of_schwartzPositionCoeff`.
* `positionCoeff_velocityMul` (25.18), `mFourierCoeff_const_mul`,
  `ae_slice_of_ae_cylinderMeasure` — helpers.
* **`tsum_integral_etaDerivWord_srcCoeff` (25.19)** — tex B Thm 3's second display, with its
  per-mode step `integral_norm_sq_etaDerivWord_srcCoeff` and the summability corollary
  `summable_integral_norm_sq_etaDerivWord_srcCoeff` that the same identity yields.
* `velocityMomentSq` (25.20a) — tex B **Def 11**; **`momentEquivalence` (25.20)** — tex B
  **Cor 1**, with the explicit constants `2^{-m}(2π)^{n-d}` and `(2π)^{n-d}`; and
  `momentEquivalence_of_dim_eq` (25.20b).
* **`noCommutatorBridge` (25.21)** — tex B **Thm 5** — and
  `noCommutatorBridge_sobolevGevrey`, its `A = W_{σ,λ,s}` specialization.
-/

namespace CylinderFourier

open MeasureTheory Internal.TorusBox
open scoped ENNReal FourierTransform SchwartzMap LineDeriv CylinderFourier

variable {d n : ℕ}

/-! ## Items 25.10–25.11 — the two operators -/

/-- **Item 25.10.  The `η`-derivative attached to a coordinate word** (tex B **Def 9**'s
`∂_η^α`, word form). -/
noncomputable def etaDerivWord {N : ℕ} (j : Fin N → Fin n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  LineDeriv.iteratedLineDerivOpCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (wordDir j)

theorem etaDerivWord_apply {N : ℕ} (j : Fin N → Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    etaDerivWord j g = ∂^{wordDir j} g := rfl

@[simp]
theorem etaDerivWord_nil (j : Fin 0 → Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    etaDerivWord j g = g := rfl

theorem wordDir_tail {N : ℕ} (j : Fin (N + 1) → Fin n) :
    Fin.tail (wordDir j) = wordDir (Fin.tail j) := rfl

theorem etaDerivWord_succ {N : ℕ} (j : Fin (N + 1) → Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    etaDerivWord j g
      = ∂_{(EuclideanSpace.single (j 0) (1 : ℝ) : EuclideanSpace ℝ (Fin n))}
          (etaDerivWord (Fin.tail j) g) := by
  rw [etaDerivWord_apply, LineDeriv.iteratedLineDerivOp_succ_left, wordDir_tail,
    etaDerivWord_apply]
  rfl

theorem etaDerivWord_apply_eq_fderiv (i : Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (η : EuclideanSpace ℝ (Fin n)) :
    etaDerivWord (fun _ : Fin 1 => i) g η
      = fderiv ℝ (g : EuclideanSpace ℝ (Fin n) → ℂ) η
          (EuclideanSpace.single i (1 : ℝ)) := rfl

/-- The `(2π)⁻¹`-dilation of velocity frequency, as a continuous linear equivalence.  It is one
because `2π ≠ 0`; this is what keeps the source-normalized transform inside `𝓢`. -/
noncomputable def twoPiInvCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) ((2 * Real.pi)⁻¹)
    (by simp only [ne_eq, inv_eq_zero]; positivity)).toContinuousLinearEquiv

@[simp]
theorem twoPiInvCLE_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    twoPiInvCLE n x = (2 * Real.pi)⁻¹ • x := rfl

/-- **Item 25.11.  The source's velocity transform, as an operator on `𝓢`** (tex B **Def 2**,
velocity leg): Mathlib's Schwartz Fourier transform followed by the frequency dilation
`η ↦ (2π)⁻¹ η`, i.e. the source's *unnormalized* transform `g ↦ ∫ e^{-i⟪v,·⟫} g`. -/
noncomputable def srcFtCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE n)).comp
    (SchwartzMap.fourierTransformCLM ℂ)

theorem srcFtCLM_eq_comp (n : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    srcFtCLM n g
      = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE n) (𝓕 g) := rfl

/-- **Item 25.11.**  The defining pointwise equation: `srcFtCLM` is Mathlib's `𝓕` read at the
dilated frequency. -/
theorem srcFtCLM_apply_eq_fourier (n : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (η : EuclideanSpace ℝ (Fin n)) :
    srcFtCLM n g η = 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) ((2 * Real.pi)⁻¹ • η) := rfl

/-- **Item 25.12.  Tex B Def 2's velocity integral, verbatim**:
`srcFtCLM n g η = ∫ v, e^{-i⟪v,η⟫} g v`, with **no constant**. -/
theorem srcFtCLM_apply (n : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (η : EuclideanSpace ℝ (Fin n)) :
    srcFtCLM n g η
      = ∫ v : EuclideanSpace ℝ (Fin n),
          Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ))) * g v := by
  rw [srcFtCLM_apply_eq_fourier, fourier_apply_inv_twoPi_smul]

/-! ## Item 25.13 — multiplication by a velocity monomial -/

theorem hasTemperateGrowth_coord (i : Fin n) :
    (fun v : EuclideanSpace ℝ (Fin n) => ((v i : ℝ) : ℂ)).HasTemperateGrowth := by
  have h : (fun v : EuclideanSpace ℝ (Fin n) => ((v i : ℝ) : ℂ))
      = ⇑(Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) := by
    funext v; rfl
  rw [h]
  exact ContinuousLinearMap.hasTemperateGrowth _

/-- **Item 25.13.  Multiplication by a single velocity coordinate**, as a continuous linear
operator on `𝓢`. -/
noncomputable def coordMulCLM (i : Fin n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun v : EuclideanSpace ℝ (Fin n) => ((v i : ℝ) : ℂ))

@[simp]
theorem coordMulCLM_apply (i : Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    coordMulCLM i g v = ((v i : ℝ) : ℂ) * g v := by
  rw [coordMulCLM, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord i), smul_eq_mul]

/-- **Item 25.13.  Multiplication by the velocity monomial of a word** (the source's `v^α f`). -/
noncomputable def wordMulCLM : ∀ {N : ℕ}, (Fin N → Fin n) →
    (𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  | 0, _ => ContinuousLinearMap.id ℂ _
  | (_ + 1), j => (coordMulCLM (j 0)).comp (wordMulCLM (Fin.tail j))

@[simp]
theorem wordMulCLM_nil (j : Fin 0 → Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    wordMulCLM j g = g := rfl

theorem wordMulCLM_succ {N : ℕ} (j : Fin (N + 1) → Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    wordMulCLM j g = coordMulCLM (j 0) (wordMulCLM (Fin.tail j) g) := rfl

@[simp]
theorem wordMulCLM_apply {N : ℕ} (j : Fin N → Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    wordMulCLM j g v = ((wordMonomial j v : ℝ) : ℂ) * g v := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [wordMulCLM_succ, coordMulCLM_apply, ih, wordMonomial_succ]
      push_cast
      ring

/-! ## Item 25.14 — tex B Thm 3, the exact duality -/

/-- Every coordinate function is the inner product against the corresponding unit vector. -/
theorem inner_single_eq_apply (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    (inner ℝ v (EuclideanSpace.single i (1 : ℝ)) : ℝ) = v i := by
  have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) v
  simpa using h

/-- Multiplication by the *dilated* coordinate function `x ↦ ⟪x, (2π)⁻¹ e_i⟫`, which is what
Mathlib's `lineDerivOp_fourier_eq` produces along the direction `(2π)⁻¹ e_i`, is
`(2π)⁻¹ · coordMulCLM i`.  Proved pointwise so that no mixed `ℝ`/`ℂ` scalar tower on `𝓢` has to
be synthesized. -/
theorem smulLeftCLM_inner_twoPiInv_single (i : Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
        (fun x : EuclideanSpace ℝ (Fin n) =>
          (inner ℝ x ((2 * Real.pi)⁻¹ •
            (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) : ℝ)) g
      = ((((2 * Real.pi)⁻¹ : ℝ) : ℂ)) • coordMulCLM i g := by
  have hg : (fun x : EuclideanSpace ℝ (Fin n) =>
      (inner ℝ x ((2 * Real.pi)⁻¹ •
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) : ℝ)
      ).HasTemperateGrowth :=
    ((innerSL ℝ).flip ((2 * Real.pi)⁻¹ •
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)))).hasTemperateGrowth
  ext v
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smul_apply, coordMulCLM_apply,
    real_inner_smul_right, inner_single_eq_apply, smul_eq_mul]
  exact Complex.real_smul.trans (by push_cast; ring)

/-- **The first-order case of tex B Thm 3.**  One `η`-derivative of the source-normalized
transform is `(-i)` times the transform of multiplication by the corresponding velocity
coordinate:

`∂_{e_i} (srcFtCLM g) = (-i) • srcFtCLM (v_i g)`.

The `(2π)`s cancel **exactly**: the chain rule through the `(2π)⁻¹`-dilation contributes
`(2π)⁻¹` and Mathlib's `lineDerivOp_fourier_eq` contributes `-(2πi)`.  This cancellation is why
the source's constant is the clean `(-i)^{|α|}`, and it happens *only* in the source-normalized
convention — which is the payoff of blueprint item 24. -/
theorem lineDerivOp_srcFtCLM (i : Fin n) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))} (srcFtCLM n g)
      = (-Complex.I) • srcFtCLM n (coordMulCLM i g) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact hpi
  set C := SchwartzMap.compCLMOfContinuousLinearEquiv (F := ℂ) ℂ (twoPiInvCLE n) with hC
  have hstep : ∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))} (srcFtCLM n g)
      = C (∂_{(2 * Real.pi)⁻¹ •
          (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))} (𝓕 g)) := by
    rw [srcFtCLM_eq_comp, hC]
    simpa using SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ)
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) (twoPiInvCLE n) (𝓕 g)
  have hscalar : (-(2 * (Real.pi : ℂ) * Complex.I)) * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ))
      = -Complex.I := by
    push_cast
    field_simp
  calc ∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))} (srcFtCLM n g)
      = C (𝓕 (-(2 * (Real.pi : ℂ) * Complex.I) •
            SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
              (fun x => (inner ℝ x ((2 * Real.pi)⁻¹ •
                (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) : ℝ)) g)) := by
        rw [hstep, SchwartzMap.lineDerivOp_fourier_eq g ((2 * Real.pi)⁻¹ •
          (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)))]
    _ = C (𝓕 ((-Complex.I) • coordMulCLM i g)) := by
        rw [smulLeftCLM_inner_twoPiInv_single, smul_smul, hscalar]
    _ = (-Complex.I) • srcFtCLM n (coordMulCLM i g) := by
        rw [FourierTransform.fourier_smul (-Complex.I), map_smul, srcFtCLM_eq_comp]

/-- **Item 25.14.  TEX B THM 3 — the exact `η`-derivative / velocity-monomial duality.**

`∂_η^α f̂ = (-i)^{|α|} · (widehat{v^α f})`,

per word (weakening (k) does not touch it: the identity is exact and word-order independent).
The constant is the source's clean `(-i)^{|α|}`, **with no `(2π)`** — see `lineDerivOp_srcFtCLM`
for why. -/
theorem etaDerivWord_srcFtCLM {N : ℕ} (j : Fin N → Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    etaDerivWord j (srcFtCLM n g) = (-Complex.I) ^ N • srcFtCLM n (wordMulCLM j g) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [etaDerivWord_succ, ih (Fin.tail j), LineDeriv.lineDerivOp_smul,
        lineDerivOp_srcFtCLM, wordMulCLM_succ, smul_smul, pow_succ]

/-! ## Item 25.15 — the per-mode Plancherel consequence of tex B Thm 3 -/

/-- **Item 25.15.  The "consequently" clause of tex B Thm 3, per mode.**

`∫ |∂_η^j f̂(η)|² dη = (2π)^n ∫ |v^j f(v)|² dv`.

The `(2π)^n` is the frequency-dilation Jacobian (item 24.12); the rest is `‖(-i)^N‖ = 1` and
Plancherel for Schwartz functions. -/
theorem integral_norm_sq_etaDerivWord_srcFtCLM {N : ℕ} (j : Fin N → Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ η : EuclideanSpace ℝ (Fin n), ‖etaDerivWord j (srcFtCLM n g) η‖ ^ 2
      = (2 * Real.pi) ^ n
          * ∫ v : EuclideanSpace ℝ (Fin n),
              ‖((wordMonomial j v : ℝ) : ℂ) * g v‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := wordMulCLM j g with hh
  have hpt : ∀ η : EuclideanSpace ℝ (Fin n),
      ‖etaDerivWord j (srcFtCLM n g) η‖ ^ 2 = ‖𝓕 (h : _ → ℂ) ((2 * Real.pi)⁻¹ • η)‖ ^ 2 := by
    intro η
    rw [etaDerivWord_srcFtCLM]
    have hval : ((-Complex.I) ^ N • srcFtCLM n h) η = (-Complex.I) ^ N * srcFtCLM n h η := by
      simp
    rw [hval, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
      srcFtCLM_apply_eq_fourier]
  have hdil := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun ξ : EuclideanSpace ℝ (Fin n) => ‖𝓕 (h : _ → ℂ) ξ‖ ^ 2) ((2 * Real.pi)⁻¹)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← inv_pow, inv_inv,
    abs_of_pos (by positivity : (0:ℝ) < (2 * Real.pi) ^ n)] at hdil
  have hplan : ∫ ξ : EuclideanSpace ℝ (Fin n), ‖𝓕 (h : _ → ℂ) ξ‖ ^ 2
      = ∫ v : EuclideanSpace ℝ (Fin n), ‖h v‖ ^ 2 :=
    SchwartzMap.integral_norm_sq_fourier h
  calc ∫ η : EuclideanSpace ℝ (Fin n), ‖etaDerivWord j (srcFtCLM n g) η‖ ^ 2
      = ∫ η : EuclideanSpace ℝ (Fin n), ‖𝓕 (h : _ → ℂ) ((2 * Real.pi)⁻¹ • η)‖ ^ 2 := by
        exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (2 * Real.pi) ^ n * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖𝓕 (h : _ → ℂ) ξ‖ ^ 2 := hdil
    _ = (2 * Real.pi) ^ n * ∫ v : EuclideanSpace ℝ (Fin n),
          ‖((wordMonomial j v : ℝ) : ℂ) * g v‖ ^ 2 := by
        rw [hplan]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        simp only [hh, wordMulCLM_apply]

/-! ## Items 25.16–25.17 — the coefficient-side `η`-Sobolev seminorm  [tex B **Def 10**] -/

/-- **Item 25.16.  Tex B Def 10's coefficient-side `η`-Sobolev seminorm** `𝓓_m(a)²`, word form:

`𝓓_m(a)² := ∑_{N ≤ m} ∑_{|j| = N} ∑ₖ ∫ |∂_η^j a(k, η)|² dη`.

The source's "whenever the derivatives are meaningful" is discharged by taking the coefficient
family Schwartz-valued (Design 2); word-indexed (weakening (k)). -/
noncomputable def etaSobolevSq (m : ℕ)
    (a : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ℝ :=
  ∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n,
    ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n), ‖etaDerivWord j (a k) η‖ ^ 2

/-- **Item 25.17.  Design 2 — Schwartz position coefficients.**  The faithful Lean reading of tex
B's "sufficiently regular and rapidly decaying in `v`": every position Fourier coefficient `f_k`
of `F` is a.e. a Schwartz function of the velocity.

**Disclosed weakening (m).** -/
def SchwartzPositionCoeff (F : CylinderL2 d n)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  ∀ k : Fin d → ℤ, (positionCoeff d n k F : EuclideanSpace ℝ (Fin n) → ℂ)
    =ᵐ[volume] (b k : EuclideanSpace ℝ (Fin n) → ℂ)

/-- **Item 25.17.**  Under `SchwartzPositionCoeff`, the source-normalized mixed coefficient of `F`
at the lattice point `k` *is* the source velocity transform of the Schwartz representative `b k`
(a.e. in the source frequency). -/
theorem srcCoeff_eq_srcFtCLM_of_schwartzPositionCoeff {F : CylinderL2 d n}
    {b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hb : SchwartzPositionCoeff F b)
    (k : Fin d → ℤ) :
    (fun η => srcCoeff d n F (k, η)) =ᵐ[volume] fun η => srcFtCLM n (b k) η := by
  have hLp : positionCoeff d n k F = (b k).toLp 2 volume := by
    refine Lp.ext ?_
    exact (hb k).trans (SchwartzMap.coeFn_toLp (b k) (p := 2) (by norm_num) volume).symm
  have hslice : (fun ξ => (Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ))
      =ᵐ[volume] fun ξ => 𝓕 (b k : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
    refine (coeFn_Fcyl_slice d n F k).trans ?_
    rw [hLp, Plancherel.VelocityFactor.velocityFtₗᵢ_toLp_schwartz]
    exact SchwartzMap.coeFn_toLp (𝓕 (b k)) (p := 2) (by norm_num) volume
  exact (quasiMeasurePreserving_inv_twoPi_smul n).ae_eq hslice

/-! ## Item 25.18 — the position coefficient commutes with a velocity-only multiplier -/

/-- Pulling a constant out of a position Fourier coefficient. -/
theorem mFourierCoeff_const_mul (c : ℂ) (h : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => c * h x) k
      = c * UnitAddTorus.mFourierCoeff h k := by
  rw [mFourierCoeff_eq_integral_torusMeasure, mFourierCoeff_eq_integral_torusMeasure]
  calc ∫ x, UnitAddTorus.mFourier (-k) x • (c * h x) ∂(torusMeasure d)
      = ∫ x, c • (UnitAddTorus.mFourier (-k) x • h x) ∂(torusMeasure d) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul]
        ring
    _ = c * ∫ x, UnitAddTorus.mFourier (-k) x • h x ∂(torusMeasure d) := by
        rw [integral_smul, smul_eq_mul]

/-- **Item 25.18.**  Multiplication by a *velocity-only* factor commutes with taking the position
Fourier coefficient — the fact tex B uses silently in Thm 3's second display.  Stated without any
measurability hypothesis on `φ` (the blueprint's `Measurable φ` turns out to be unnecessary, since
`mFourierCoeff` only sees a.e.-classes). -/
theorem positionCoeff_velocityMul {φ : EuclideanSpace ℝ (Fin n) → ℂ} (F G : CylinderL2 d n)
    (hG : (G : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
      fun p => φ p.2 * (F : Cylinder d n → ℂ) p) (k : Fin d → ℤ) :
    (positionCoeff d n k G : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] fun v => φ v * (positionCoeff d n k F : EuclideanSpace ℝ (Fin n) → ℂ) v := by
  have hsl := ae_slice_of_ae_cylinderMeasure hG
  refine (coeFn_positionCoeff d n G k).trans ?_
  filter_upwards [hsl, coeFn_positionCoeff d n F k] with v hv hvF
  have hco : UnitAddTorus.mFourierCoeff (fun x => (G : Cylinder d n → ℂ) (x, v)) k
      = UnitAddTorus.mFourierCoeff (fun x => φ v * (F : Cylinder d n → ℂ) (x, v)) k :=
    mFourierCoeff_congr_ae hv k
  rw [hco, mFourierCoeff_const_mul, hvF]

/-! ## Item 25.19 — tex B Thm 3's second display -/

private theorem twoPi_zpow_sub_mul (d n : ℕ) :
    (2 * Real.pi) ^ (n - d : ℤ) * (2 * Real.pi) ^ d = (2 * Real.pi) ^ n := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← zpow_natCast (2 * Real.pi) d, ← zpow_add₀ hpi, sub_add_cancel, zpow_natCast]

/-- **The per-mode step behind item 25.19.**  For a single word `j` and a single lattice mode `k`,

`∫ |∂_η^j f̂(k, η)|² dη = (2π)^n ‖(v^j f)_k‖²_{L²(dv)}`.

Extracted from `tsum_integral_etaDerivWord_srcCoeff`'s proof so that the *summability* of the
left-hand side over `k` (`summable_integral_norm_sq_etaDerivWord_srcCoeff`) can be read off the
same identity instead of being carried as a hypothesis. -/
theorem integral_norm_sq_etaDerivWord_srcCoeff {N : ℕ} (j : Fin N → Fin n)
    (F G : CylinderL2 d n) (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hb : SchwartzPositionCoeff F b)
    (hG : (G : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
      fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (F : Cylinder d n → ℂ) p)
    (k : Fin d → ℤ) :
    (∫ η : EuclideanSpace ℝ (Fin n), ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2)
      = (2 * Real.pi) ^ n * ‖positionCoeff d n k G‖ ^ 2 := by
  rw [integral_norm_sq_etaDerivWord_srcFtCLM, normSq_L2_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [positionCoeff_velocityMul
    (φ := fun v : EuclideanSpace ℝ (Fin n) => ((wordMonomial j v : ℝ) : ℂ)) F G hG k,
    hb k] with v hv hbv
  rw [hv, hbv]

/-- **The `k`-summability of item 25.19's left-hand side, for free.**  Under exactly the
hypotheses of `tsum_integral_etaDerivWord_srcCoeff` — `hb` and the realization `hG` of `v^j f`
in `L²` — the family `k ↦ ∫ |∂_η^j f̂(k, η)|² dη` is summable, because it is
`(2π)^n` times the position-coefficient family of `G`, which is summable by
`summable_normSq_positionCoeff`.

This is what lets `SourceNormalized/Engine.lean`'s physical corollary (item 25.47) drop the
summability hypothesis that the coefficient-side engine (item 25.46) genuinely needs. -/
theorem summable_integral_norm_sq_etaDerivWord_srcCoeff {N : ℕ} (j : Fin N → Fin n)
    (F G : CylinderL2 d n) (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hb : SchwartzPositionCoeff F b)
    (hG : (G : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
      fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (F : Cylinder d n → ℂ) p) :
    Summable fun k : Fin d → ℤ =>
      ∫ η : EuclideanSpace ℝ (Fin n), ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2 :=
  ((summable_normSq_positionCoeff d n G).mul_left ((2 * Real.pi) ^ n)).congr fun k =>
    (integral_norm_sq_etaDerivWord_srcCoeff j F G b hb hG k).symm

/-- **Item 25.19.  Tex B Thm 3's second display.**  For a single word `j`,

`∑ₖ ∫ |∂_η^j f̂(k, η)|² dη = (2π)^{n-d} ‖v^j f‖²_{L²(Q_d × ℝⁿ)}`.

**Disclosed weakenings (m)/(n):** the source's "sufficiently regular and rapidly decaying" becomes
`SchwartzPositionCoeff F b`, and the existence of the `L²` function `G` realizing `v^j f` is
carried as the hypothesis `hG` (tex B leaves it implicit).  The `(2π)^{n-d}` constant is exact and
is a **`zpow`**. -/
theorem tsum_integral_etaDerivWord_srcCoeff {N : ℕ} (j : Fin N → Fin n)
    (F G : CylinderL2 d n) (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hb : SchwartzPositionCoeff F b)
    (hG : (G : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
      fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (F : Cylinder d n → ℂ) p) :
    (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
        ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2)
      = (2 * Real.pi) ^ (n - d : ℤ) * boxNorm d n G ^ 2 := by
  have hper : ∀ k : Fin d → ℤ,
      (∫ η : EuclideanSpace ℝ (Fin n), ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2)
        = (2 * Real.pi) ^ n * ‖positionCoeff d n k G‖ ^ 2 :=
    fun k => integral_norm_sq_etaDerivWord_srcCoeff j F G b hb hG k
  calc (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
        ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2)
      = ∑' k : Fin d → ℤ, (2 * Real.pi) ^ n * ‖positionCoeff d n k G‖ ^ 2 :=
        tsum_congr hper
    _ = (2 * Real.pi) ^ n * ∑' k : Fin d → ℤ, ‖positionCoeff d n k G‖ ^ 2 := tsum_mul_left
    _ = (2 * Real.pi) ^ n * ‖G‖ ^ 2 := by rw [← plancherel_positionCoeff d n G]
    _ = (2 * Real.pi) ^ (n - d : ℤ) * boxNorm d n G ^ 2 := by
        rw [boxNorm_sq, ← mul_assoc, twoPi_zpow_sub_mul]

/-! ## Item 25.20 — tex B Cor 1, the finite velocity-moment equivalence -/

/-- **Item 25.20a.  Tex B Def 11's physical velocity-moment norm** `𝓥_m(f)²`, in the source's box
normalization:

`𝓥_m(f)² := (2π)^d ∫_{T^d × ℝⁿ} ⟨v⟩^{2m} |f(x, v)|² d(x,v)`. -/
noncomputable def velocityMomentSq (m : ℕ) (F : CylinderL2 d n) : ℝ :=
  (2 * Real.pi) ^ d * ∫ p, velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
    ∂(cylinderMeasure d n)

theorem measurable_velocityBracket_pow (m : ℕ) :
    Measurable fun p : Cylinder d n => velocityBracket p.2 ^ (2 * m) :=
  (((continuous_mixedBracket (0 : Fin 0 → ℤ)).comp continuous_snd).measurable).pow_const _

theorem measurable_wordMonomial_sq {N : ℕ} (j : Fin N → Fin n) :
    Measurable fun p : Cylinder d n => wordMonomial j p.2 ^ 2 := by
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) => wordMonomial j v := by
    rw [show (fun v : EuclideanSpace ℝ (Fin n) => wordMonomial j v)
        = fun v => ∏ i, v (j i) from rfl]
    fun_prop
  exact ((hcont.comp continuous_snd).measurable).pow_const 2

/-- **Item 25.20.  Tex B Cor 1 — the finite velocity-moment equivalence**, with the
**explicit** constants `2^{-m}(2π)^{n-d}` and `(2π)^{n-d}` in place of the source's `≃_{n,m}`:

`2^{-m}(2π)^{n-d} 𝓥_m(f)² ≤ 𝓓_m(f̂)² ≤ (2π)^{n-d} 𝓥_m(f)²`.

Stronger than the source, which only asserts an equivalence up to unspecified constants.
Word-indexed (weakening (k)); `hb`/`hGw` are the disclosed hypotheses (m)/(n) of item 25.19,
namely that `f`'s position coefficients are Schwartz in `v` and that `v^j f ∈ L²` for every word
of length `≤ m`. -/
theorem momentEquivalence (m : ℕ) (F : CylinderL2 d n)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hb : SchwartzPositionCoeff F b)
    (Gw : ∀ N : ℕ, (Fin N → Fin n) → CylinderL2 d n)
    (hGw : ∀ N ≤ m, ∀ j : Fin N → Fin n,
      (Gw N j : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
        fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (F : Cylinder d n → ℂ) p) :
    (2 : ℝ) ^ (-(m : ℤ)) * (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m F
        ≤ etaSobolevSq m (fun k => srcFtCLM n (b k))
      ∧ etaSobolevSq m (fun k => srcFtCLM n (b k))
        ≤ (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m F := by
  have hpiPos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  -- the pointwise integrands, and their integrability
  set W : ∀ N : ℕ, (Fin N → Fin n) → Cylinder d n → ℝ :=
    fun _ j p => wordMonomial j p.2 ^ 2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 with hW
  have hWint : ∀ N ≤ m, ∀ j : Fin N → Fin n, Integrable (W N j) (cylinderMeasure d n) := by
    intro N hN j
    have hsq : Integrable (fun p => ‖(Gw N j : Cylinder d n → ℂ) p‖ ^ 2)
        (cylinderMeasure d n) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (Gw N j))).mp
        (Lp.memLp (Gw N j))
    refine hsq.congr ?_
    filter_upwards [hGw N hN j] with p hp
    rw [hW, hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hWterm : ∀ N ≤ m, ∀ j : Fin N → Fin n,
      (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2)
        = (2 * Real.pi) ^ n * ∫ p, W N j p ∂(cylinderMeasure d n) := by
    intro N hN j
    rw [tsum_integral_etaDerivWord_srcCoeff j F (Gw N j) b hb (hGw N hN j), boxNorm_sq,
      ← mul_assoc, twoPi_zpow_sub_mul, normSq_L2_eq_integral]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hGw N hN j] with p hp
    rw [hW, hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- the moment integrand
  have hmomInt : Integrable
      (fun p : Cylinder d n => momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2)
      (cylinderMeasure d n) := by
    have hsum : Integrable
        (fun p : Cylinder d n =>
          ∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n, W N j p) (cylinderMeasure d n) := by
      refine integrable_finsetSum _ fun N hN => integrable_finsetSum _ fun j _ => ?_
      exact hWint N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)) j
    refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
    exact (momentSq_mul m p.2 (‖(F : Cylinder d n → ℂ) p‖ ^ 2)).symm
  have hbrInt : Integrable
      (fun p : Cylinder d n =>
        velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2) (cylinderMeasure d n) := by
    refine Integrable.mono' (hmomInt.const_mul ((2 : ℝ) ^ m))
      (((measurable_velocityBracket_pow m).aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable F).norm).pow 2)) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    have hnn : (0 : ℝ) ≤ velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 :=
      mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : velocityBracket p.2 ^ (2 * m) ≤ (2 : ℝ) ^ m * momentSq m p.2 := by
      have h := le_momentSq m p.2
      rw [zpow_neg, zpow_natCast] at h
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [inv_mul_le_iff₀ h2m] at h
      linarith
    calc velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
        ≤ ((2 : ℝ) ^ m * momentSq m p.2) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (2 : ℝ) ^ m * (momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2) := by ring
  -- the seminorm as one integral
  have hkey : etaSobolevSq m (fun k => srcFtCLM n (b k))
      = (2 * Real.pi) ^ n
          * ∫ p, momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 ∂(cylinderMeasure d n) := by
    have hinner : ∀ N ∈ Finset.range (m + 1),
        (∑ j : Fin N → Fin n, ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
            ‖etaDerivWord j (srcFtCLM n (b k)) η‖ ^ 2)
          = (2 * Real.pi) ^ n * ∫ p, (∑ j : Fin N → Fin n, W N j p) ∂(cylinderMeasure d n) := by
      intro N hN
      have hN' : N ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
      rw [integral_finsetSum _ fun j _ => hWint N hN' j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hWterm N hN' j
    rw [etaSobolevSq, Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      ← integral_finsetSum _ fun N hN =>
        integrable_finsetSum _ fun j _ =>
          hWint N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)) j]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    exact (momentSq_mul m p.2 (‖(F : Cylinder d n → ℂ) p‖ ^ 2)).symm
  -- the two integral comparisons
  have hupper : ∫ p, momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 ∂(cylinderMeasure d n)
      ≤ ∫ p, velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
          ∂(cylinderMeasure d n) := by
    refine integral_mono hmomInt hbrInt fun p => ?_
    exact mul_le_mul_of_nonneg_right (momentSq_le m p.2) (by positivity)
  have hlower : (2 : ℝ) ^ (-(m : ℤ))
        * ∫ p, velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
            ∂(cylinderMeasure d n)
      ≤ ∫ p, momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 ∂(cylinderMeasure d n) := by
    rw [← integral_const_mul]
    refine integral_mono (hbrInt.const_mul _) hmomInt fun p => ?_
    have h := le_momentSq m p.2
    have hFnn : (0 : ℝ) ≤ ‖(F : Cylinder d n → ℂ) p‖ ^ 2 := by positivity
    calc (2 : ℝ) ^ (-(m : ℤ))
          * (velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2)
        = ((2 : ℝ) ^ (-(m : ℤ)) * velocityBracket p.2 ^ (2 * m))
            * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 := by ring
      _ ≤ momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right h hFnn
  have hvel : (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m F
      = (2 * Real.pi) ^ n
        * ∫ p, velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
            ∂(cylinderMeasure d n) := by
    rw [velocityMomentSq, ← mul_assoc, twoPi_zpow_sub_mul]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, hvel, hkey]
    calc (2 : ℝ) ^ (-(m : ℤ)) * ((2 * Real.pi) ^ n
            * ∫ p, velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
                ∂(cylinderMeasure d n))
        = (2 * Real.pi) ^ n * ((2 : ℝ) ^ (-(m : ℤ))
            * ∫ p, velocityBracket p.2 ^ (2 * m) * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
                ∂(cylinderMeasure d n)) := by ring
      _ ≤ (2 * Real.pi) ^ n
            * ∫ p, momentSq m p.2 * ‖(F : Cylinder d n → ℂ) p‖ ^ 2
                ∂(cylinderMeasure d n) := by
          exact mul_le_mul_of_nonneg_left hlower hpiPos.le
  · rw [hvel, hkey]
    exact mul_le_mul_of_nonneg_left hupper hpiPos.le

/-- **Item 25.20b.  Tex B Cor 1's equal-dimensional display.**  At `n = d` the balanced mixed
Plancherel contributes no `(2π)`-factor at all. -/
theorem momentEquivalence_of_dim_eq (d m : ℕ) (F : CylinderL2 d d)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hb : SchwartzPositionCoeff F b)
    (Gw : ∀ N : ℕ, (Fin N → Fin d) → CylinderL2 d d)
    (hGw : ∀ N ≤ m, ∀ j : Fin N → Fin d,
      (Gw N j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
        fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (F : Cylinder d d → ℂ) p) :
    (2 : ℝ) ^ (-(m : ℤ)) * velocityMomentSq m F
        ≤ etaSobolevSq m (fun k => srcFtCLM d (b k))
      ∧ etaSobolevSq m (fun k => srcFtCLM d (b k)) ≤ velocityMomentSq m F := by
  obtain ⟨h1, h2⟩ := momentEquivalence m F b hb Gw hGw
  rw [sub_self, zpow_zero, mul_one] at h1
  rw [sub_self, zpow_zero, one_mul] at h2
  exact ⟨h1, h2⟩

/-! ## Item 25.21 — tex B Thm 5, the no-commutator derivative bridge -/

/-- **Item 25.21.  Tex B Thm 5 — the no-commutator derivative bridge.**

If `g_A` realizes the mixed multiplier `A` applied to `f` in the *source* frequency variable
(`srcRealizes`), then the coefficient-side `η`-Sobolev seminorm of `A · f̂` is two-sidedly
controlled by the physical velocity moments of `g_A`:

`2^{-m}(2π)^{n-d} 𝓥_m(g_A)² ≤ 𝓓_m(A f̂)² ≤ (2π)^{n-d} 𝓥_m(g_A)²`.

The first conclusion clause certifies that the Schwartz family `fun k => srcFtCLM n (b k)` really
*is* `A · f̂` (per `k`, a.e. in `η`) — so the bound is obtained with **no Leibniz expansion and no
commutator**, which is the theorem's entire point (tex B Remark 2). -/
theorem noCommutatorBridge (m : ℕ) (A : MixedSymbol d n) (F gA : CylinderL2 d n)
    (hA : srcRealizes d n A F gA)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hb : SchwartzPositionCoeff gA b)
    (Gw : ∀ N : ℕ, (Fin N → Fin n) → CylinderL2 d n)
    (hGw : ∀ N ≤ m, ∀ j : Fin N → Fin n,
      (Gw N j : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
        fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (gA : Cylinder d n → ℂ) p) :
    (∀ k : Fin d → ℤ, (fun η => A (k, η) * srcCoeff d n F (k, η))
        =ᵐ[volume] fun η => srcFtCLM n (b k) η)
      ∧ (2 : ℝ) ^ (-(m : ℤ)) * (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m gA
          ≤ etaSobolevSq m (fun k => srcFtCLM n (b k))
      ∧ etaSobolevSq m (fun k => srcFtCLM n (b k))
          ≤ (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m gA := by
  obtain ⟨h1, h2⟩ := momentEquivalence m gA b hb Gw hGw
  refine ⟨fun k => ?_, h1, h2⟩
  have hslice := ae_slice_of_ae_coeffMeasure hA k
  refine (Filter.EventuallyEq.symm ?_).trans (srcCoeff_eq_srcFtCLM_of_schwartzPositionCoeff hb k)
  filter_upwards [hslice] with η hη
  exact hη

/-- **Item 25.21, specialization.**  Tex B Thm 5's "in particular" clause, at the Sobolev–Gevrey
symbol `A = W_{σ,λ,s}`. -/
theorem noCommutatorBridge_sobolevGevrey (m : ℕ) (σ lam s : ℝ) (F gA : CylinderL2 d n)
    (hA : srcRealizes d n (fun p => ((sobolevGevreyWeight σ lam s p.1 p.2 : ℝ) : ℂ)) F gA)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hb : SchwartzPositionCoeff gA b)
    (Gw : ∀ N : ℕ, (Fin N → Fin n) → CylinderL2 d n)
    (hGw : ∀ N ≤ m, ∀ j : Fin N → Fin n,
      (Gw N j : Cylinder d n → ℂ) =ᵐ[cylinderMeasure d n]
        fun p => ((wordMonomial j p.2 : ℝ) : ℂ) * (gA : Cylinder d n → ℂ) p) :
    (∀ k : Fin d → ℤ,
        (fun η => ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ) * srcCoeff d n F (k, η))
          =ᵐ[volume] fun η => srcFtCLM n (b k) η)
      ∧ (2 : ℝ) ^ (-(m : ℤ)) * (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m gA
          ≤ etaSobolevSq m (fun k => srcFtCLM n (b k))
      ∧ etaSobolevSq m (fun k => srcFtCLM n (b k))
          ≤ (2 * Real.pi) ^ (n - d : ℤ) * velocityMomentSq m gA :=
  noCommutatorBridge m _ F gA hA b hb Gw hGw

end CylinderFourier
