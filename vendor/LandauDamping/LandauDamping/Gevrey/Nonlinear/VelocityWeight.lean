import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FiberNorm
import LandauDamping.Gevrey.Background.Calculus
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SigmaDeriv
import LandauDamping.Gevrey.Nonlinear.Constants

/-!
# P08 slice 4 — the velocity weight against the regularizer

`S_ε` commutes with `B`, with `𝒟ₜ` and with every Fourier multiplier, but **not** with
multiplication by `v^γ`. This module is where that mismatch is quantified on the coefficient side.

## What is here, and what is not

Landed: the `|γ| = 1` half of `lem:P08-vSeps` (`eq:P08-calculus` at `|δ| = 1`, then one product
rule), the multiplier bound of `def:P08-mult` with its finiteness in **conclusion** position, and
the two functionals of `eq:P08-Efunctional`/`eq:P08-Dfunctional` with the Cauchy–Schwarz step
`eq:P08-D1`.

**Elsewhere, in two sibling modules that import this one** (the `~300`-line seam; this module is
the base-case and definitions layer): the multi-index expansion `eq:P08-vSeps` itself (blueprint
item 34) and `eq:P08-vSeps-comm` (35) are in `Gevrey/Nonlinear/VelocityExpansion.lean`, and
`lem:P08-vSeps-norm` (37) and `lem:P08-H1` (41) are in `Gevrey/Nonlinear/VelocityNorm.lean`. All
four are proved; the register entry `MATH-P08-vSeps-multiindex` that recorded their absence is
discharged.

## Gate G4-A, and the tripwire

`eq:P08-calculus` is reached **only at `N = 1`**, where the repository's
`Background.calculus_fourier_velocityMonomial` needs a word `jw : Fin 1 → Fin d` and
`fun _ => j` is one for free. So the frequency-derivative rule is never invoked at a bare
multi-index with no word given, and neither `MATH-P07-wordindex` nor `MATH-P07-normseam` fires.
That is gate **G4-A**, and it is deliberate: the alternative (`G4-B`, the tex's own route through
the multi-index rule plus an iterated Leibniz expansion) was measured to fire both open register
entries and to need one of them amended.

The same choice shows up as a *regularity* saving: at `N = 1` the conversion
`iteratedFDeriv ℝ 1 → fderiv` is `iteratedFDeriv_one_apply` and needs no permutation symmetry, so
everything below runs at `DifferentiableAt` rather than `ContDiff ℝ ∞`.

**Tripwire — still live, and now with a measurement behind it:** if the multi-index expansion
appears to need `∂^β_η \widehat{u} = …` at a bare `β`, that is G4-B and it is a human decision, not
a mid-run one. The route taken is induction on `γ` from the `|γ| = 1` case
(`VelocityExpansion.lean`), never a bare-multi-index rule. G4-B was priced again when that induction
was written: `loogle` for `iteratedFDeriv _ _ (fun x => _ * _)` returns **only**
`norm_iteratedFDeriv_mul_le`, a norm bound, so Mathlib has no multivariate Leibniz *identity* to
reuse and one would have to be built — at finite order, where permutation symmetry of
`iteratedFDeriv` exists only for analytic functions, which is `MATH-P07-normseam`. Do not
re-derive it.

## The carrier, and why the transform bridge is free

Everything is stated on the coefficient side, over
`FieldTrace.MixedCoeffField d d = LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ` — the type
AnalysisBase's trilinear layer is written over, so §5–§7 of the blueprint compose with no bridge.

The mixed transform factors through the velocity transform with **no work at all**:
`CylinderFourier.srcCoeffIntegral d n F k η` is by definition
`∫ v, e^{−i⟪v,η⟫} · (mFourierCoeff (F(·,v)) k) dv`, and `Background.srcFourier φ η` is by
definition (`srcFourier_apply`) `∫ v, e^{−i⟪v,η⟫} φ(v) dv`. So the mixed coefficient at mode `k`
**is** the velocity transform of the `k`-th torus-Fourier fiber
(`srcCoeffIntegral_eq_srcFourier_fiberCoeff`), and every `η`-derivative statement can be made
fibrewise. This is why `def:P08-mult`'s velocity leg needs no new integration theory.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-vSeps` (`eq:P08-vSeps`) at
`|γ| = 1`, `eq:P08-calculus`, `def:P08-mult` (the operator-norm clause), `eq:P08-Efunctional`,
`eq:P08-Dfunctional`, `eq:P08-D1`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier CoordSobolev FieldTrace MeasureTheory MultiIndex Hermite GaussianSymbol
open scoped ContDiff ENNReal

variable {d n : ℕ}

/-! ## The mixed transform is the velocity transform of a torus-Fourier fiber -/

/-- The `k`-th **torus-Fourier fiber** of a cylinder field: `f_k(v) = (2π)^{−d}∫_{Q_d} f(x,v)
e^{−ik·x}dx`, the inner leg of `def:P08-fourier`. -/
noncomputable def fiberCoeff (F : CylinderL2 d n) (k : Fin d → ℤ)
    (v : EuclideanSpace ℝ (Fin n)) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k

/-- **The transform bridge, and it is definitional.** The mixed source-normalized coefficient at
mode `k` is the source's velocity Fourier transform of the `k`-th torus-Fourier fiber:

    f̂(k, ·) = srcFourier (f_k).

Both sides are the same Bochner integral — `srcCoeffIntegral`'s defining integral is
`srcFourier_apply`'s at `φ = f_k` — so this costs a `funext` and nothing else.

⚠️ **It reaches one side of `eq:P08-calculus`, not both.** Corrected at the R1/R2 audit: this
docstring said the bridge is "what lets `eq:P08-calculus` be applied to the *mixed* coefficient
one mode at a time". It applies to a `CylinderL2` element, so it reaches the right-hand side
`û`; the left-hand side `widehat{v_j u}` needs `fiberCoeff (v_j · F) k = v_j · fiberCoeff F k`,
which requires `v_j · F` to be `L²` — exactly the `MemLp` obligation the fibrewise statement was
chosen to avoid — and nothing here commutes `v_j` past `fiberCoeff`. So
`srcFourier_velocityMul_eq_deriv` is fibrewise, and reaching the left-hand side needs that
commutation proved separately.

✅ **Superseded 2026-08-08, and the superseding is the point.** This paragraph used to end "**no
mixed-coefficient form of `eq:P08-calculus` exists in this repository**; a consumer wanting one
must prove that commutation first." That is no longer true:
`Nonlinear.srcCoeffIntegral_velocityMul` (`Gevrey/Nonlinear/Decomposition/Extensionality.lean`)
supplies exactly the missing step — the mixed coefficient of an `L²` realization of `v^γ F` **is**
`srcFourierVelocityMul γ (fiberCoeff F k)` — and slice 11a spends it. It is *conditional*, on the
naming hypothesis that some `CylinderL2` element realizes `v^γ F`, which is precisely the `MemLp`
obligation named above; so the obstruction was real and the resolution carries it as a hypothesis
rather than discharging it.

The correction is recorded here rather than only downstream because the sentence it replaces was
an **instruction to a future reader** — "must prove that commutation first" — and a reader who
followed it would have set out to prove something the tree already had. That is the failure this
repository's fidelity record exists to prevent, caught at the slice-11 audit. -/
theorem srcCoeffIntegral_eq_srcFourier_fiberCoeff (F : CylinderL2 d n) (k : Fin d → ℤ) :
    srcCoeffIntegral d n F k = Background.srcFourier (fiberCoeff F k) := by
  funext η
  rw [srcCoeffIntegral_apply, Background.srcFourier_apply]
  rfl

/-! ## Smoothness of the regularizer symbol in `η` -/

/-- The regularizer symbol is `C^∞` in the velocity frequency, for every fixed mode: after
`mixedBracket_sq` it is `exp` of an affine function of `‖η‖²`, and the squared norm of an inner
product space is smooth.

No sign hypothesis on `ε` — `ε` enters only as `ε²`, matching `sepsSymbol`'s own regime. -/
theorem contDiff_sepsSymbol (ε : ℝ) (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin n) => sepsSymbol ε k ζ) := by
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin n) => sepsSymbol ε k ζ)
      = fun ζ => Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2 + ‖ζ‖ ^ 2)) := by
    funext ζ
    rw [sepsSymbol_def, mixedBracket_sq]
  rw [hfun]
  exact Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ)))

/-- The complex-valued reading of the symbol is differentiable in `η`; the form the product rule
consumes. -/
theorem differentiable_ofReal_sepsSymbol (ε : ℝ) (k : Fin d → ℤ) :
    Differentiable ℝ (fun ζ : EuclideanSpace ℝ (Fin n) => ((sepsSymbol ε k ζ : ℝ) : ℂ)) := by
  have hr : Differentiable ℝ (fun ζ : EuclideanSpace ℝ (Fin n) => sepsSymbol ε k ζ) :=
    (contDiff_sepsSymbol ε k).differentiable (by simp)
  exact fun ζ => Complex.ofRealCLM.differentiableAt.comp ζ (hr ζ)

/-! ## `eq:P08-calculus` at `|δ| = 1` -/

/-- **`eq:P08-calculus` at `|δ| = 1`** (P07 `lem:P07-calculus`(ii)):

    \widehat{v_j u}(η) = i ∂_{η_j} \widehat{u}(η).

`∂_{η_j}` is `CoordSobolev.euclidCoordDerivX`, the coordinate derivative on the `ℓ²` frequency
space where `η` lives.

Regime: `N = 1` of the repository's `Background.calculus_fourier_velocityMonomial`, with the
witnessing word `fun _ => j`; see the module docstring on gate G4-A. The hypotheses are the
repository's disclosed form of the source's `⟨v⟩^{|δ|}u ∈ L¹` — `∀ n ≤ 1, Integrable (‖v‖^n‖φ v‖)`
plus a.e.-strong measurability — inherited unchanged from `Background.calculus_deriv_fourier`. -/
theorem srcFourier_velocityMul_eq_deriv (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ p : ℕ, p ≤ 1 → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ v‖))
    (hmeas : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) (η : EuclideanSpace ℝ (Fin d)) :
    Background.srcFourier (fun v => ((v j : ℝ) : ℂ) * φ v) η
      = Complex.I * euclidCoordDerivX j (Background.srcFourier φ) η := by
  have hdiff : DifferentiableAt ℝ (Background.srcFourier φ) η := by
    have hcd : ContDiff ℝ ((1 : ℕ) : ℕ∞) (Background.srcFourier φ) :=
      Background.calculus_contDiff_srcFourier φ hφ
    exact (hcd.differentiable (by simp)) η
  have hword : (fun v : EuclideanSpace ℝ (Fin d) => ∏ _i : Fin 1, ((v j : ℝ) : ℂ))
      = fun v : EuclideanSpace ℝ (Fin d) => ((v j : ℝ) : ℂ) := by
    funext v
    simp
  have hmono := Background.calculus_fourier_velocityMonomial φ hφ hmeas (fun _ : Fin 1 => j) η
  rw [euclidCoordDerivX_eq_fderiv j η hdiff, ← iteratedFDeriv_one_apply
    (f := Background.srcFourier φ) (x := η) (fun _ : Fin 1 => EuclideanSpace.single j (1 : ℝ))]
  simpa [hword, pow_one] using hmono

/-! ## `eq:P08-vSeps` at `|γ| = 1` -/

/-- **`lem:P08-vSeps` at `|γ| = 1`**, on the coefficient side: one product rule.

    i ∂_{η_j}(σ_ε · ĥ) = σ_ε · (i ∂_{η_j} ĥ) + i (∂_{η_j}σ_ε) · ĥ .

Read through `eq:P08-calculus` the left side is `\widehat{v_j S_ε h}` and the first right-hand
summand is `\widehat{S_ε(v_j h)}`, so this **is** the `|γ| = 1` commutator
`[v_j, S_ε] = i T_{∂_{η_j}σ_ε}`; the module keeps the derivative spelling because that is the form
the induction on `γ` consumes.

Regime: `ĥ` differentiable at `η`, `ε` arbitrary. No smoothness on `σ_ε` is *assumed* — it is
supplied from `contDiff_gaussian_euclid`, the Gaussian being entire. **No iterated Leibniz rule and
no multi-index derivative rule appears here**, which is the point of gate G4-A. -/
theorem velocityMul_sepsSymbol_single (ε : ℝ) (k : Fin d → ℤ) (j : Fin d)
    (hh : EuclideanSpace ℝ (Fin d) → ℂ) (η : EuclideanSpace ℝ (Fin d))
    (hdiff : DifferentiableAt ℝ hh η) :
    Complex.I * euclidCoordDerivX j (fun ζ => ((sepsSymbol ε k ζ : ℝ) : ℂ) * hh ζ) η
      = ((sepsSymbol ε k η : ℝ) : ℂ) * (Complex.I * euclidCoordDerivX j hh η)
        + Complex.I * euclidCoordDerivX j (fun ζ => ((sepsSymbol ε k ζ : ℝ) : ℂ)) η * hh η := by
  rw [euclidCoordDerivX_mul j η (differentiable_ofReal_sepsSymbol ε k η) hdiff]
  ring

/-! ## `def:P08-mult` — the multiplier bound, with finiteness in conclusion position -/

/-- Multiplication of a coefficient field by a real symbol, `T_μ` on the coefficient side. -/
noncomputable def weightMul (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ :=
  fun k η => ((μ k η : ℝ) : ℂ) * a k η

theorem weightMul_apply (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    weightMul μ a k η = ((μ k η : ℝ) : ℂ) * a k η :=
  rfl

/-- **`def:P08-mult`, the operator-norm clause, fibrewise.** A Fourier multiplier with symbol
bounded by `C` is bounded by `C` on each `L²_η` fiber, **and the image fiber is again `L²`**.

⚠️ **The `MemLp` conclusion is not decoration.** `fiberL2` is `(eLpNorm …).toReal`, so on a
non-`L²` fiber it silently returns `0` — the `toReal ⊤ = 0` trap this repository has been bitten by
four times. A version concluding only the inequality would therefore be a true statement about a
junk value, and nothing downstream could use it to discharge the finiteness it exists to supply. So
the finiteness is in **conclusion** position, where a consumer can actually consume it. -/
theorem memLp_and_fiberL2_weightMul_le
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ) {C : ℝ}
    (hμ : ∀ k η, |μ k η| ≤ C)
    (hμm : ∀ k, AEStronglyMeasurable (μ k) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin d → ℤ)
    (ha : MemLp (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (weightMul μ a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ∧ fiberL2 (weightMul μ a) k ≤ C * fiberL2 a k := by
  have hmeas : AEStronglyMeasurable (weightMul μ a k)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hμm k)).mul ha.aestronglyMeasurable
  have hbound : ∀ᵐ η : EuclideanSpace ℝ (Fin n),
      ‖weightMul μ a k η‖ ≤ C * ‖a k η‖ := by
    filter_upwards with η
    rw [weightMul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hμ k η) (norm_nonneg _)
  have hCnn : (0 : ℝ) ≤ C := le_trans (abs_nonneg _) (hμ k 0)
  have hle : eLpNorm (weightMul μ a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ≤ ENNReal.ofReal C * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    refine (eLpNorm_mono_ae_real hmeas hbound).trans ?_
    have := eLpNorm_const_smul_le (c := C) (f := fun η => ‖a k η‖)
      (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    simpa [Pi.smul_def, smul_eq_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hCnn,
      eLpNorm_norm (a k) ha.aestronglyMeasurable] using this
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr ?_, ?_⟩
  · exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.eLpNorm_lt_top)
  · have hfin : eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
      ha.eLpNorm_ne_top
    calc fiberL2 (weightMul μ a) k
        ≤ (ENNReal.ofReal C
            * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal := by
          refine ENNReal.toReal_mono ?_ hle
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      _ = C * fiberL2 a k := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnn, fiberL2]

/-- **`def:P08-mult`, the operator-norm clause, on the mixed `ℓ²_k L²_η` norm.**
`‖T_μ u‖ ≤ (sup_{k,η}|μ|)·‖u‖`, with the summability of the image in **conclusion** position.

⚠️ **The hypothesis `hsum` is necessary, and the inequality is false without it.** `mixedL2` is
`√(∑' k, fiberL2 · k ^ 2)`, and a real `tsum` of a non-summable family is `0` by convention. So for
`u ∉ ℓ²_k L²_η` the right-hand side reads `C · 0 = 0` while the left need not — take `μ` supported
on finitely many modes. `hsum` together with `ha` is exactly the source's `u ∈ L²(𝕋^d×ℝ^d)`, i.e.
`ass:P08-R`(Rb)'s finiteness, so nothing is assumed that the source does not.

This is the second half of the `toReal ⊤` discipline of `memLp_and_fiberL2_weightMul_le`: there the
trap was `(eLpNorm = ⊤).toReal = 0` fibrewise, here it is `(non-summable).tsum = 0` across modes.
Both are silent, and both are answered by putting the finiteness where a consumer can use it. -/
theorem summable_and_mixedL2_weightMul_le
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ) {C : ℝ}
    (hμ : ∀ k η, |μ k η| ≤ C)
    (hμm : ∀ k, AEStronglyMeasurable (μ k) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (ha : ∀ k, MemLp (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hsum : Summable fun k => fiberL2 a k ^ 2) :
    (Summable fun k => fiberL2 (weightMul μ a) k ^ 2)
      ∧ mixedL2 (weightMul μ a) ≤ C * mixedL2 a := by
  have hCnn : (0 : ℝ) ≤ C := le_trans (abs_nonneg _) (hμ 0 0)
  have hfib : ∀ k, fiberL2 (weightMul μ a) k ^ 2 ≤ C ^ 2 * fiberL2 a k ^ 2 := by
    intro k
    have h := (memLp_and_fiberL2_weightMul_le μ hμ hμm a k (ha k)).2
    calc fiberL2 (weightMul μ a) k ^ 2 ≤ (C * fiberL2 a k) ^ 2 := by
          exact pow_le_pow_left₀ (fiberL2_nonneg _ k) h 2
      _ = C ^ 2 * fiberL2 a k ^ 2 := by ring
  have hmaj : Summable fun k : Fin d → ℤ => C ^ 2 * fiberL2 a k ^ 2 := hsum.mul_left _
  have hsum' : Summable fun k : Fin d → ℤ => fiberL2 (weightMul μ a) k ^ 2 :=
    hmaj.of_nonneg_of_le (fun k => sq_nonneg _) hfib
  refine ⟨hsum', ?_⟩
  have htsum : (∑' k : Fin d → ℤ, fiberL2 (weightMul μ a) k ^ 2)
      ≤ C ^ 2 * ∑' k : Fin d → ℤ, fiberL2 a k ^ 2 := by
    rw [← tsum_mul_left]
    exact hsum'.tsum_le_tsum hfib hmaj
  calc mixedL2 (weightMul μ a)
      = Real.sqrt (∑' k : Fin d → ℤ, fiberL2 (weightMul μ a) k ^ 2) := rfl
    _ ≤ Real.sqrt (C ^ 2 * ∑' k : Fin d → ℤ, fiberL2 a k ^ 2) := Real.sqrt_le_sqrt htsum
    _ = C * mixedL2 a := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hCnn, mixedL2]

/-! ## `eq:P08-Efunctional`, `eq:P08-Dfunctional` and `eq:P08-D1` -/

/-- **`eq:P08-Efunctional` / the linear half of `eq:P08-Dfunctional`.** The sum of the mixed
`ℓ²_k L²_η` norms of a family of coefficient fields indexed by the multi-indices of degree `≤ m`.

`𝖤(t)` is this at the family `β ↦ B v^β f_ε(t)`, and **`𝖣₁(t)` is the same functional at the family
`β ↦ ⟨∇⟩^{s/2}B v^β f_ε(t)`** — the source's two symbols name one functional applied to two
families, and the module records that rather than duplicating a definition. -/
noncomputable def sumMixedL2 (m : ℕ)
    (F : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∑ β ∈ multiIndexLeDeg d m, mixedL2 (F β)

/-- **`eq:P08-Dfunctional`.** `𝖣(t) = ∑_{|β| ≤ m}‖⟨∇⟩^{s/2}B v^β f_ε(t)‖²`, the *squared* sum. -/
noncomputable def sumMixedL2Sq (m : ℕ)
    (F : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∑ β ∈ multiIndexLeDeg d m, mixedL2 (F β) ^ 2

theorem sumMixedL2_nonneg (m : ℕ)
    (F : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ sumMixedL2 m F :=
  Finset.sum_nonneg fun β _ => mixedL2_nonneg (F β)

theorem sumMixedL2Sq_nonneg (m : ℕ)
    (F : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ sumMixedL2Sq m F :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **`eq:P08-D1`, and Step 5 of `thm:P08-main` — the same inequality.**

    (∑_{|β| ≤ m} ‖·‖)² ≤ N_m ∑_{|β| ≤ m} ‖·‖² .

At the `⟨∇⟩^{s/2}`-weighted family this is `𝖣₁(t)² ≤ N_m 𝖣(t)`, which is `eq:P08-D1`; at the
unweighted family it is `𝖤(t)² ≤ N_m ∑_{|β| ≤ m}‖F_β‖²`, which is Step 5. The source states them
separately; they are one Cauchy–Schwarz on the counting measure of `{|β| ≤ m}`, and `N_m` enters as
the cardinality of that set and nothing more — which is exactly the only property of `N_m` that
`thm:P08-main` uses. -/
theorem sumMixedL2_sq_le (m : ℕ)
    (F : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    sumMixedL2 m F ^ 2 ≤ (Nm d m : ℝ) * sumMixedL2Sq m F := by
  rw [sumMixedL2, sumMixedL2Sq, Nm]
  exact sq_sum_le_card_mul_sum_sq

/-- **`lem:P09-QE`, left half, at the `mixedL2` carrier — `𝖰 ≤ 𝖤²`.**

    ∑_{|β| ≤ m} ‖·‖² ≤ (∑_{|β| ≤ m} ‖·‖)² .

The companion of `sumMixedL2_sq_le`, and the direction that has no `N_m`: expanding the square of
the sum produces every square plus the nonnegative cross terms. At the family `β ↦ B v^β f_ε(t)`
this is `𝖰(t) ≤ 𝖤(t)²`, the half of `eq:P09-QE` used to convert the initial datum
(`𝖰(0) ≤ 𝖤(0)² ≤ ε₀²`), while `sumMixedL2_sq_le` is the half used to return to `Ener_ε`.

Like its companion, this uses only that the index set `{|β| ≤ m}` is finite and the summands are
nonnegative — never `N_m = binom(m+d, d)`. -/
theorem sumMixedL2Sq_le_sumMixedL2_sq (m : ℕ)
    (F : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    sumMixedL2Sq m F ≤ sumMixedL2 m F ^ 2 := by
  rw [sumMixedL2, sumMixedL2Sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun β _ => mixedL2_nonneg (F β)

end LandauDamping.Nonlinear
