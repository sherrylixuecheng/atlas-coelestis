import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Realize
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice

/-!
# Bounded mixed multipliers as continuous linear maps

The bundling layer over `Multiplier/Realize.lean`. That file is deliberately
*unbundled* -- design fork `F2-partial`: every bound is per-`f` and
hypothesis-carrying (`Realizes`, `boundedMultiplier`, `norm_le_of_realizes`), so
nothing there presupposes that a symbol defines a total operator. This file supplies
the total operator for the one case where it exists unconditionally: a symbol bounded
**everywhere** on the coefficient index.

## Main declarations

* `multiplierFun` -- the underlying map, `multiplierApply` with its `MemLp` side
  condition discharged from the uniform symbol bound;
* `multiplierCLM` -- the same map bundled as `CylinderL2 d n →L[ℂ] CylinderL2 d n`,
  with `opNorm_multiplierCLM_le : ‖multiplierCLM m hm hC‖ ≤ C`;
* `gevreyInvSymbol` -- the reciprocal Sobolev-Gevrey weight as a symbol, with its
  uniform bound `1` and its `coeffMeasure`-measurability, i.e. the data that makes
  `multiplierCLM` produce the inverse Gevrey multiplier `m(D)⁻¹`.

## Consumers, and one half that has none

`multiplierCLM` and its API are what `LandauDamping`'s `RegularizedVP.SepsXast`,
`gradVSepsXast` and `gradZSepsXast` are built from -- the regularizer `S_ε` and its
two gradient composites, at the dilated Gaussian and gradient symbols.

The `gevreyInv*` half is **currently unconsumed**. It was written for that
repository's `physicalOf` (the recovery `m(D)⁻¹ ∘ A₀`, branch (P-B) of its gate
`G3`), which landed on 2026-08-21 and was reverted the same day: a nontrivial
frequency multiplier does not commute with pointwise multiplication by a
`(z,v)`-dependent field, which makes that packet's `L2SkewBridgeData` unsatisfiable.
Its `physicalOf` is now the plain carrier inclusion. Kept anyway -- this is
general-purpose infrastructure over a named symbol, and `LandauDamping`'s register
records the omission as `HYG-P16-gevrey-inv-unconsumed` rather than deleting it.

## Why linearity is not a computation

`multiplierApply` is `(Fcyl).symm` of an explicit `MemLp.toLp`, so proving additivity
by unfolding would mean comparing two `Lp` classes through a `toLp`. Instead every
algebraic law here is proved by **uniqueness of the realizer**: `realizes_add` /
`realizes_smul` say the candidate satisfies the defining relation, and
`realize_unique` says there is only one element that does. That keeps the proofs to
three lines each and independent of how `multiplierApply` is implemented.

## On the omitted `0 ≤ C`

A uniform bound `∀ p, ‖m p‖ ≤ C` already forces `0 ≤ C`, because `CoeffIndex d n` is
inhabited for every `d n` -- see `nonneg_of_forall_norm_le`. So no nonnegativity
hypothesis is carried anywhere in this file; `norm_le_of_realizes_of_forall` in
`Realize.lean` makes the same choice.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal InnerProductSpace CylinderFourier

variable {d n : ℕ}

/-! ## The uniform bound is automatically nonnegative -/

/-- A uniform symbol bound is nonnegative: `CoeffIndex d n` is inhabited, and a norm is
nonnegative. This is why no `0 ≤ C` hypothesis appears in this file. -/
theorem nonneg_of_forall_norm_le {m : MixedSymbol d n} {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C) :
    0 ≤ C :=
  (norm_nonneg (m default)).trans (hC default)

/-! ## The underlying map -/

/-- The action of a **uniformly bounded** symbol on `CylinderL2 d n`.

`multiplierApply` with its `MemLp` side condition discharged once and for all by
`memLp_formalCoeff_of_bound`; the point of the definition is that it takes no
per-`f` hypothesis, so it can be bundled. -/
noncomputable def multiplierFun (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f : CylinderL2 d n) : CylinderL2 d n :=
  multiplierApply m f
    (memLp_formalCoeff_of_bound hm (Filter.Eventually.of_forall hC) f)

/-- `multiplierFun` realizes the symbol: its coefficients are `m · f̂` a.e. This is the
defining property, and every algebraic law below is proved from it plus uniqueness. -/
theorem realizes_multiplierFun (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f : CylinderL2 d n) : Realizes m f (multiplierFun m hm hC f) :=
  realizes_multiplierApply m f _

/-- Any realizer *is* `multiplierFun`, by uniqueness. The recognition principle. -/
theorem multiplierFun_eq_of_realizes {m : MixedSymbol d n}
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    {f g : CylinderL2 d n} (h : Realizes m f g) : multiplierFun m hm hC f = g :=
  realize_unique (realizes_multiplierFun m hm hC f) h

theorem multiplierFun_add (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f₁ f₂ : CylinderL2 d n) :
    multiplierFun m hm hC (f₁ + f₂) = multiplierFun m hm hC f₁ + multiplierFun m hm hC f₂ :=
  multiplierFun_eq_of_realizes hm hC
    (realizes_add (realizes_multiplierFun m hm hC f₁) (realizes_multiplierFun m hm hC f₂))

theorem multiplierFun_smul (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (c : ℂ) (f : CylinderL2 d n) :
    multiplierFun m hm hC (c • f) = c • multiplierFun m hm hC f :=
  multiplierFun_eq_of_realizes hm hC (realizes_smul c (realizes_multiplierFun m hm hC f))

/-- The operator bound, pointwise in `f`: `norm_le_of_realizes_of_forall` at the
canonical realizer. -/
theorem norm_multiplierFun_le (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f : CylinderL2 d n) : ‖multiplierFun m hm hC f‖ ≤ C * ‖f‖ :=
  norm_le_of_realizes_of_forall hC (realizes_multiplierFun m hm hC f)

/-! ## The bundled operator -/

/-- **A uniformly bounded mixed Fourier multiplier as a continuous linear map.**

Additivity and homogeneity come from uniqueness of the realizer; the operator bound is
`norm_multiplierFun_le`. This is the total operator that `Multiplier/Realize.lean`
deliberately does not build in general -- it exists here only because the symbol bound
is assumed at **every** coefficient index, not almost everywhere. -/
noncomputable def multiplierCLM (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C) :
    CylinderL2 d n →L[ℂ] CylinderL2 d n :=
  LinearMap.mkContinuous
    { toFun := multiplierFun m hm hC
      map_add' := multiplierFun_add m hm hC
      map_smul' := multiplierFun_smul m hm hC } C
    (norm_multiplierFun_le m hm hC)

@[simp] theorem multiplierCLM_apply (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f : CylinderL2 d n) : multiplierCLM m hm hC f = multiplierFun m hm hC f := rfl

/-- The bundled operator realizes the symbol. -/
theorem realizes_multiplierCLM (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f : CylinderL2 d n) : Realizes m f (multiplierCLM m hm hC f) :=
  realizes_multiplierFun m hm hC f

/-- **The operator norm is bounded by the symbol bound**: `‖T_m‖ ≤ C`.

This is the statement that is not expressible about an unbundled multiplier at all, and
it is why the bundling exists. -/
theorem opNorm_multiplierCLM_le (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C) :
    ‖multiplierCLM m hm hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ (nonneg_of_forall_norm_le hC) _

/-- At symbol bound `1` the operator is a contraction. -/
theorem norm_multiplierCLM_apply_le_of_le_one (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) (hC : ∀ p, ‖m p‖ ≤ 1)
    (f : CylinderL2 d n) : ‖multiplierCLM m hm hC f‖ ≤ ‖f‖ := by
  simpa using norm_multiplierFun_le m hm hC f

/-! ## The reciprocal Sobolev-Gevrey symbol

The reciprocal of the Sobolev-Gevrey weight, i.e. the inverse Gevrey multiplier
`m(D)⁻¹` whose symbol is `⟨k,η⟩^{-σ} e^{-lam⟨k,η⟩^{s}}`. It is bounded by `1` for
`0 ≤ σ`, `0 ≤ lam`, so `multiplierCLM` makes it a contraction on `CylinderL2`.

**This section currently has no consumer**; see the module docstring. -/

/-- The reciprocal Sobolev-Gevrey weight as a mixed symbol, `ℂ`-valued and uncurried. -/
noncomputable def gevreyInvSymbol (σ lam s : ℝ) : MixedSymbol d n :=
  fun p => (((sobolevGevreyWeight σ lam s p.1 p.2)⁻¹ : ℝ) : ℂ)

theorem gevreyInvSymbol_apply (σ lam s : ℝ) (p : CoeffIndex d n) :
    gevreyInvSymbol (d := d) (n := n) σ lam s p
      = (((sobolevGevreyWeight σ lam s p.1 p.2)⁻¹ : ℝ) : ℂ) := rfl

/-- **The symbol bound.** `|⟨k,η⟩^{-σ} e^{-lam⟨k,η⟩^{s}}| ≤ 1` for `0 ≤ σ`, `0 ≤ lam` --
this is `sobolevGevreyWeight_inv_le_one`, which is the source's `opNorm_mDinv_le`. -/
theorem norm_gevreyInvSymbol_le_one {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    (p : CoeffIndex d n) : ‖gevreyInvSymbol (d := d) (n := n) σ lam s p‖ ≤ 1 := by
  rw [gevreyInvSymbol_apply, Complex.norm_real, Real.norm_of_nonneg
    (sobolevGevreyWeight_inv_pos σ lam s p.1 p.2).le]
  exact sobolevGevreyWeight_inv_le_one hσ hlam s p.1 p.2

/-- Each velocity-frequency slice of the reciprocal weight is continuous, hence
a.e.-strongly-measurable. -/
theorem continuous_gevreyInvSymbol_slice (σ lam s : ℝ) (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin n) =>
      gevreyInvSymbol (d := d) (n := n) σ lam s (k, η) :=
  Complex.continuous_ofReal.comp (continuous_sobolevGevreyWeight_inv σ lam s k)

/-- The reciprocal weight is `coeffMeasure`-a.e.-strongly-measurable.

Assembled fibrewise: `coeffMeasure = count ⊗ volume`, so per-`k` slice measurability
suffices (`aestronglyMeasurable_coeffMeasure_of_forall_slice`). There is no uncurried
measurability lemma for `sobolevGevreyWeight` itself -- only the per-`k` ones -- which is
why this goes through the slice bridge. -/
theorem aestronglyMeasurable_gevreyInvSymbol (σ lam s : ℝ) :
    AEStronglyMeasurable (gevreyInvSymbol (d := d) (n := n) σ lam s) (coeffMeasure d n) :=
  aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
    (continuous_gevreyInvSymbol_slice σ lam s k).aestronglyMeasurable

/-- **The inverse Gevrey multiplier `m(D)⁻¹` as a contraction on `CylinderL2 d n`.**

The object `LandauDamping`'s `DEC-7` asks for: a genuine bounded operator whose symbol
is `⟨k,η⟩^{-σ}e^{-lam⟨k,η⟩^{s}}`, with operator norm at most `1`. That entry is open
again and this declaration is unconsumed; see the module docstring. -/
noncomputable def gevreyInvCLM {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ) :
    CylinderL2 d n →L[ℂ] CylinderL2 d n :=
  multiplierCLM (gevreyInvSymbol σ lam s) (aestronglyMeasurable_gevreyInvSymbol σ lam s)
    (norm_gevreyInvSymbol_le_one hσ hlam s)

/-- `gevreyInvCLM` has operator norm at most `1`. -/
theorem opNorm_gevreyInvCLM_le_one {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ) :
    ‖gevreyInvCLM (d := d) (n := n) hσ hlam s‖ ≤ 1 :=
  opNorm_multiplierCLM_le _ _ _

/-- `gevreyInvCLM` is a contraction, pointwise. -/
theorem norm_gevreyInvCLM_le {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    (f : CylinderL2 d n) : ‖gevreyInvCLM (d := d) (n := n) hσ hlam s f‖ ≤ ‖f‖ :=
  norm_multiplierCLM_apply_le_of_le_one _ _ _ f

/-- `gevreyInvCLM` realizes the reciprocal weight as its symbol -- the statement that says
it really is `m(D)⁻¹` and not merely *some* contraction. -/
theorem realizes_gevreyInvCLM {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    (f : CylinderL2 d n) :
    Realizes (gevreyInvSymbol σ lam s) f (gevreyInvCLM (d := d) (n := n) hσ hlam s f) :=
  realizes_multiplierCLM _ _ _ f

end CylinderFourier
