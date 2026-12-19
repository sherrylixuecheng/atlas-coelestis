import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Integral-form Plancherel coincidence on `L¹ ∩ L²`

Mathlib's `L²`-Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ` (and its isometry
`MeasureTheory.Lp.norm_fourier_eq`, "Plancherel") is built by Schwartz-density extension
on `Lp _ 2`.  It is an *abstract* operator on `Lp`; mathlib does **not** ship a lemma
identifying it, as a function, with the **pointwise integral** Fourier transform
`Real.fourierIntegral`/`VectorFourier.fourierIntegral` (the `𝓕` notation on functions) for
the non-Schwartz functions that occur in practice.

This module supplies exactly that missing coincidence on `L¹ ∩ L²`:

* `lpFourier_coeFn_ae_eq_fourierIntegral` — for `h : E → ℂ` with `Integrable h` and
  `MemLp h 2`, the `Lp`-`L²` Fourier transform of `h.toLp 2` coincides almost everywhere
  with the integral transform `𝓕 h`:
  `⇑(𝓕 (hL2.toLp h)) =ᵐ[volume] 𝓕 h`.

The proof routes through tempered distributions, using only mathlib infrastructure:

1. `MeasureTheory.Lp.fourier_toTemperedDistribution_eq` — the `Lp`-`L²` transform agrees with
   the distributional Fourier transform on `Lp 2`;
2. `TemperedDistribution.fourier_apply` — `𝓕 T φ = T (𝓕 φ)` (duality);
3. `MeasureTheory.Lp.toTemperedDistribution_apply` — the `Lp`/integrable function pairing
   `T f φ = ∫ x, φ x • f x`;
4. `SchwartzMap.fourier_coe` — the Schwartz Fourier transform coerces to the integral
   transform;
5. `VectorFourier.integral_fourierIntegral_smul_eq_flip` — the multiplication / self-adjointness
   formula `∫ (𝓕 f) • g = ∫ f • (𝓕 g)` (with `(innerₗ E).flip = innerₗ E`, `flip_innerₗ`);
6. `ae_eq_of_integral_contDiff_smul_eq` — two locally integrable functions with the same
   integral against every smooth compactly supported test function are a.e. equal.

No proof placeholders are used, and the `L¹ ∩ L²` hypothesis bundle is **not** strengthened
to Schwartz.  This is a reusable harmonic-analysis lemma; see the resolution of issue
`P00A-M007b-001`.
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped FourierTransform RealInnerProductSpace ContDiff

namespace FourierPlancherelL1L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lpFourier_schwartz_pairing {h : E → ℂ} (hL2 : MemLp h 2)
    (φ : 𝓢(E, ℂ)) :
    (Lp.toTemperedDistribution (𝓕 (hL2.toLp h) : Lp ℂ 2 (volume : Measure E))) φ =
      ∫ x, (𝓕 (φ : E → ℂ)) x • h x := by
  rw [← Lp.fourier_toTemperedDistribution_eq (hL2.toLp h),
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hL2.coeFn_toLp] with x hx
  have hf : (⇑(𝓕 φ : 𝓢(E, ℂ))) x = (𝓕 (φ : E → ℂ)) x :=
    congrFun (SchwartzMap.fourier_coe φ) x
  exact congrArg₂ (fun a b : ℂ => a • b) hf hx

private theorem fourierIntegral_schwartz_pairing {h : E → ℂ} (hint : Integrable h)
    (φ : 𝓢(E, ℂ)) :
    ∫ ξ, (𝓕 (φ : E → ℂ)) ξ • h ξ = ∫ x, φ x • (𝓕 h) x := by
  have hLcont : Continuous fun p : E × E => (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]; exact continuous_inner
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (L := innerₗ E) (f := (φ : E → ℂ)) (g := h)
    Real.continuous_fourierChar hLcont φ.integrable hint
  rw [flip_innerₗ] at hflip
  exact hflip

private theorem integral_real_smul_eq_complex_smul (g : E → ℝ) (f : E → ℂ) :
    ∫ x, g x • f x = ∫ x, (g x : ℂ) • f x :=
  integral_congr_ae (ae_of_all _ fun _ => Complex.real_smul)

/-- **Integral-form Plancherel coincidence on `L¹ ∩ L²`.**

For `h : E → ℂ` that is both `Integrable` and in `L²` (`MemLp h 2`), the abstract
`L²`-`Lp` Fourier transform of `h.toLp 2` coincides almost everywhere with the pointwise
integral Fourier transform `𝓕 h`.

This is the lemma that lets one transport the `Lp`-Plancherel isometry
`MeasureTheory.Lp.norm_fourier_eq` to the integral transform `𝓕 h` of a non-Schwartz
`L¹ ∩ L²` function.  Proof via tempered distributions (see the module docstring). -/
theorem lpFourier_coeFn_ae_eq_fourierIntegral
    {h : E → ℂ} (hint : Integrable h) (hL2 : MemLp h 2) :
    (𝓕 (hL2.toLp h) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 h := by
  -- name the `Lp`-`L²` transform (pins the type so coercions/`outParam`s stay determined)
  let G : Lp ℂ 2 (volume : Measure E) := 𝓕 (hL2.toLp h)
  change (G : E → ℂ) =ᵐ[volume] (𝓕 h : E → ℂ)
  -- inner product as a (jointly) continuous bilinear form
  have hLcont : Continuous fun p : E × E => (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]; exact continuous_inner
  -- both sides are locally integrable, so the test-function uniqueness lemma applies
  have hGloc : LocallyIntegrable (⇑G) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  have hFhcont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous (μ := (volume : Measure E)) (L := innerₗ E)
      Real.continuous_fourierChar hLcont hint
  have hFhloc : LocallyIntegrable (𝓕 h) volume := hFhcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq (f := (G : E → ℂ)) (f' := (𝓕 h : E → ℂ))
    hGloc hFhloc ?_
  intro g hg_diff hg_supp
  -- complexify the real test function `g` to a Schwartz function `φ`
  have hcs : HasCompactSupport (fun x : E => (g x : ℂ)) :=
    hg_supp.comp_left (g := Complex.ofReal) (by simp)
  have hcd : ContDiff ℝ ∞ (fun x : E => (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let φ : 𝓢(E, ℂ) := hcs.toSchwartzMap hcd
  -- the `Lp`-Fourier transform `G`, paired with `φ`, equals `∫ φ • G`
  have key1 : (Lp.toTemperedDistribution G) φ = ∫ x, (⇑φ) x • (⇑G) x :=
    Lp.toTemperedDistribution_apply _ _
  -- via the distributional Fourier transform it also equals `∫ (𝓕 φ) • h`
  have key2 : (Lp.toTemperedDistribution G) φ = ∫ x, (𝓕 (⇑φ)) x • h x :=
    lpFourier_schwartz_pairing hL2 φ
  have hmul := fourierIntegral_schwartz_pairing hint φ
  -- combine: `∫ φ • G = ∫ φ • 𝓕 h`
  have eqfin : ∫ x, (⇑φ) x • (⇑G) x = ∫ x, (⇑φ) x • (𝓕 h) x :=
    key1.symm.trans (key2.trans hmul)
  -- translate the `ℝ`-scalar test integrals into the `ℂ`-scalar `φ`-integrals
  exact (integral_real_smul_eq_complex_smul g (G : E → ℂ)).trans
    (eqfin.trans (integral_real_smul_eq_complex_smul g (𝓕 h)).symm)

end FourierPlancherelL1L2
