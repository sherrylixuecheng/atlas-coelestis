import Mathlib
import AnalysisBase.HarmonicAnalysis.ConvolutionLp
import LandauDamping.Base.FieldTrace.FiberSobolev.GaussianKernelBounds

/-!
# Young's convolution inequality `L¹ ∗ L² → L²` on `X d` -- P00A `M008.c`

For `f g : X d → ℂ` with `f ∈ L¹` and `g ∈ L²`, the analyst convolution
`η ↦ ∫ ξ, f ξ · g (η − ξ)` is a.e. defined, lies in `L²`, and satisfies

    ‖f ∗ g‖_{L²} ≤ ‖f‖_{L¹} · ‖g‖_{L²}.

This is what puts `J_ε h_k = ϑ̂_ε ∗ S_ε a k` in `L²`: `M008.b` gives the kernel in `L¹`,
`M008.a` gives the fibre in `L²`.

## What the base supplies, and what it does not

The argument is the continuous Minkowski inequality plus translation invariance, and the base
has the hard part:

* **`Volterra.lintegral_rpow_lintegral_le` is a base citation and fully general** -- it is
  stated for arbitrary σ-finite/s-finite measures on arbitrary measurable spaces, so it applies
  to `volume` on `X d` unchanged. This is the genuinely difficult ingredient and none of it is
  re-proved here.
* **Its `AEMeasurable` upgrade is *not* citable.** The base has exactly this lemma
  (`ConvolutionLp.lean` line 402) but it is `private`, so the `_aemeasurable_X` lemma
  below re-derives it. The upgrade is needed because the vector-valued surface supplies
  `G η ξ = ‖F η ξ‖ₑ`, which is only `AEMeasurable`. **A `private` in the base forcing a duplicate
  downstream is worth recording**: the fix at promotion time is to drop the `private`, not to
  keep two copies.
* **`Volterra.eLpNorm_integral_le_lintegral_eLpNorm` is specialized to `ℝ`**
  (`{F : ℝ → ℝ → E}`, `volume` on `ℝ`), so the parametric-integral surface is re-stated here over
  a general σ-finite `μ` and instantiated at `volume` on `X d`. The proof is the base's,
  unchanged; only the measure is abstracted.
* `Volterra.young_convolution_Lp` is likewise on `ℝ`, hence not usable.

So `M008.c` is a **generalization of existing base content from `ℝ` to a general measure**, not
new mathematics. The source's own note says it is "a candidate for promotion to a shared
convolution module (deferred to `M014`)", and that assessment stands: **the right end state is
to generalize the base's `ConvolutionLp` in place and delete this module.** Recorded as a
deferred task rather than done here, because widening a base theorem's signature is a
cross-repository edit and decision `D1` routes those through a batch.

## The two facts specific to `X d`

Both are about `volume` on `Fin d → ℝ` being an additive Haar measure:

* `measurePreserving_sub_right` gives translation invariance of `eLpNorm`, which is what makes
  the inner `η`-slice norm `‖f ξ‖ₑ · ‖g‖_{L²}` independent of `ξ`;
* `quasiMeasurePreserving_sub` gives joint a.e.-strong measurability of `(η,ξ) ↦ f ξ · g (η−ξ)`.

Everything else is exponent bookkeeping at `p = 2`.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1899-2141 (milestone
`M008.c`) at TestProject tag `phase4-reference` (`d806e17`). Statements and proofs verbatim;
`Volterra.lintegral_rpow_lintegral_le` now resolves to `AnalysisBase`'s.
-/

open MeasureTheory
open Geometry
open scoped BigOperators ENNReal NNReal

namespace FieldTrace

variable {d : ℕ}

/-- **`M008.c` (integral-Minkowski, `AEMeasurable` upgrade).** The same conclusion as the base's
`Volterra.lintegral_rpow_lintegral_le`, requiring only that the uncurried integrand be
`AEMeasurable` for the product measure.

Replace `G` by its measurable representative, apply the measurable inequality, and transfer both
iterated integrals back -- the right-hand one through `Prod.swap`.

**The base has this lemma but `private`**; see the module docstring. -/
private theorem lintegral_rpow_lintegral_le_aemeasurable_X
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SFinite ν]
    {p : ℝ} (hp : 1 ≤ p)
    {G : α → β → ℝ≥0∞} (hG : AEMeasurable (Function.uncurry G) (μ.prod ν)) :
    (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
  set g := AEMeasurable.mk (Function.uncurry G) hG with hgdef
  have hg_meas : Measurable g := hG.measurable_mk
  have hgae : Function.uncurry G =ᵐ[μ.prod ν] g := hG.ae_eq_mk
  have hmain : (∫⁻ t, (∫⁻ s, g (t, s) ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (g (t, s)) ^ p ∂μ) ^ (1 / p) ∂ν :=
    Volterra.lintegral_rpow_lintegral_le (μ := μ) (ν := ν) hp
      (G := fun t s => g (t, s)) hg_meas
  have hLHS : (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ)
      = ∫⁻ t, (∫⁻ s, g (t, s) ∂ν) ^ p ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hgae] with t ht
    have hi : (∫⁻ s, G t s ∂ν) = ∫⁻ s, g (t, s) ∂ν := lintegral_congr_ae ht
    rw [hi]
  have hswap : ∀ᵐ z ∂(ν.prod μ), Function.uncurry G z.swap = g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hgae
  have hRHS : (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν)
      = ∫⁻ s, (∫⁻ t, (g (t, s)) ^ p ∂μ) ^ (1 / p) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with s hs
    have hi : (∫⁻ t, (G t s) ^ p ∂μ) = ∫⁻ t, (g (t, s)) ^ p ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with t ht
      exact congrArg (· ^ p) ht
    rw [hi]
  rw [hLHS, hRHS]
  exact hmain

/-- **`M008.c` (vector-valued continuous Minkowski over one σ-finite measure).** The `Lᵖ` norm of
a parametric Bochner integral is controlled by the integral of the `Lᵖ` norms, and the parametric
integral is itself `Lᵖ`.

**This is the base's `Volterra.eLpNorm_integral_le_lintegral_eLpNorm` with the measure
abstracted** from `volume` on `ℝ` to a general σ-finite `μ`; the proof is unchanged. -/
private theorem eLpNorm_integral_le_lintegral_eLpNorm_X
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {F : α → α → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ))
    (h_rhs : (∫⁻ s, eLpNorm (fun t => F t s) p μ ∂μ) ≠ ∞) :
    MemLp (fun t => ∫ s, F t s ∂μ) p μ ∧
    eLpNorm (fun t => ∫ s, F t s ∂μ) p μ
      ≤ ∫⁻ s, eLpNorm (fun t => F t s) p μ ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    rwa [ENNReal.toReal_one] at this
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hGmeas : AEMeasurable (Function.uncurry fun t s => ‖F t s‖ₑ) (μ.prod μ) :=
    hF.enorm
  have hmink := lintegral_rpow_lintegral_le_aemeasurable_X
    (μ := μ) (ν := μ) hpr1 hGmeas
  have hInt : AEStronglyMeasurable (fun t => ∫ s, F t s ∂μ) μ := hF.integral_prod_right'
  have hbound1 : eLpNorm (fun t => ∫ s, F t s ∂μ) p μ
      ≤ (∫⁻ t, (∫⁻ s, ‖F t s‖ₑ ∂μ) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hInt]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (div_nonneg zero_le_one hpr0.le)
    refine ENNReal.rpow_le_rpow ?_ hpr0.le
    exact enorm_integral_le_lintegral_enorm _
  have hbound : eLpNorm (fun t => ∫ s, F t s ∂μ) p μ
      ≤ ∫⁻ s, eLpNorm (fun t => F t s) p μ ∂μ := by
    refine hbound1.trans (hmink.trans (le_of_eq (lintegral_congr_ae ?_)))
    filter_upwards [hF.prodMk_right] with s hs
    exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hs).symm
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).mpr
    (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr h_rhs)), hbound⟩

/-- **`M008.c` (translation invariance on `X d`).** `volume` on `Fin d → ℝ` is an additive Haar
measure, so translating by a fixed `s` preserves `eLpNorm`. -/
private theorem eLpNorm_comp_sub_right_X {E : Type*} [NormedAddCommGroup E]
    (g : X d → E) (s : X d) {p : ℝ≥0∞} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun t => g (t - s)) p volume = eLpNorm g p volume :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_sub_right volume s)

/-- **`M008.c` (joint measurability of the convolution integrand).** `(η,ξ) ↦ f ξ · g (η − ξ)` is
a.e.-strongly measurable for the product measure: the `ξ`-factor by `comp_snd`, the shifted
`g`-factor through the quasi-measure-preserving difference map. -/
private theorem aestronglyMeasurable_convolutionIntegrand_X {p : ℝ≥0∞} {f g : X d → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    AEStronglyMeasurable
      (Function.uncurry fun η ξ => f ξ * g (η - ξ)) (volume.prod volume) := by
  have hfs : AEStronglyMeasurable (fun z : X d × X d => f z.2) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  have hgsub : AEStronglyMeasurable (fun z : X d × X d => g (z.1 - z.2)) (volume.prod volume) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)
  exact hfs.mul hgsub

private theorem ae_aestronglyMeasurable_convolutionIntegrand_slice_X {p : ℝ≥0∞} {f g : X d → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    ∀ᵐ η ∂volume, AEStronglyMeasurable (fun ξ => f ξ * g (η - ξ)) volume :=
  (aestronglyMeasurable_convolutionIntegrand_X hf hg).prodMk_left

/-- **`M008.c` (the inner slice norm).** For fixed `ξ`, the `η`-slice has `eLpNorm` exactly
`‖f ξ‖ₑ · ‖g‖_{Lᵖ}` -- **independent of `ξ`**, which is what translation invariance buys and what
makes the outer integral factor. -/
private theorem eLpNorm_convolutionIntegrand_slice_X {p : ℝ≥0∞} {f g : X d → ℂ}
    (hg : AEStronglyMeasurable g volume) (ξ : X d) :
    eLpNorm (fun η => f ξ * g (η - ξ)) p volume = ‖f ξ‖ₑ * eLpNorm g p volume := by
  have hsmul : (fun η => f ξ * g (η - ξ)) = f ξ • fun η => g (η - ξ) := by
    funext η; simp [Pi.smul_apply, smul_eq_mul]
  rw [hsmul, eLpNorm_const_smul, eLpNorm_comp_sub_right_X g ξ hg]

/-- **`M008.c`.** The `ξ`-integral of the slice norms collapses to `‖f‖_{L¹} · ‖g‖_{Lᵖ}` -- the
right-hand side of Young's inequality. -/
private theorem lintegral_eLpNorm_convolutionIntegrand_X {p : ℝ≥0∞} {f g : X d → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hg_top : eLpNorm g p volume ≠ ∞) :
    (∫⁻ ξ, eLpNorm (fun η => f ξ * g (η - ξ)) p volume ∂volume)
      = eLpNorm f 1 volume * eLpNorm g p volume := by
  calc (∫⁻ ξ, eLpNorm (fun η => f ξ * g (η - ξ)) p volume ∂volume)
      = ∫⁻ ξ, ‖f ξ‖ₑ * eLpNorm g p volume ∂volume :=
        lintegral_congr fun ξ => eLpNorm_convolutionIntegrand_slice_X hg ξ
    _ = (∫⁻ ξ, ‖f ξ‖ₑ ∂volume) * eLpNorm g p volume :=
        lintegral_mul_const' _ _ hg_top
    _ = eLpNorm f 1 volume * eLpNorm g p volume := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hf]

private theorem lintegral_eLpNorm_convolutionIntegrand_ne_top_X {p : ℝ≥0∞} {f g : X d → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    (∫⁻ ξ, eLpNorm (fun η => f ξ * g (η - ξ)) p volume ∂volume) ≠ ∞ := by
  rw [lintegral_eLpNorm_convolutionIntegrand_X hf.aestronglyMeasurable
    hg.aestronglyMeasurable hg.eLpNorm_ne_top]
  exact ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top

/-- **`M008.c` (a.e. definedness).** For `1 ≤ p < ∞` the convolution slice is integrable for
a.e. `η`. **This is not automatic and is the reason the deliverable has three conjuncts**: a
Bochner integral of a non-integrable function is junk `0`, so without this clause the
convolution would be defined but meaningless on a possibly large set. -/
private theorem ae_integrable_convolutionIntegrand_X {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f g : X d → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    ∀ᵐ η ∂volume, Integrable (fun ξ => f ξ * g (η - ξ)) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    rwa [ENNReal.toReal_one] at this
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hinv0 : 0 < 1 / p.toReal := one_div_pos.mpr hpr0
  have hGmeas : AEMeasurable
      (Function.uncurry fun η ξ => ‖f ξ * g (η - ξ)‖ₑ) (volume.prod volume) :=
    (aestronglyMeasurable_convolutionIntegrand_X hf hg).enorm
  have hH_aemeas : AEMeasurable
      (fun η => ∫⁻ ξ, ‖f ξ * g (η - ξ)‖ₑ ∂volume) volume :=
    hGmeas.lintegral_prod_right
  have hmink := lintegral_rpow_lintegral_le_aemeasurable_X
    (μ := (volume : Measure (X d))) (ν := volume) hpr1 hGmeas
  have hRHS_eq :
      (∫⁻ ξ, (∫⁻ η, (‖f ξ * g (η - ξ)‖ₑ) ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂volume)
        = ∫⁻ ξ, eLpNorm (fun η => f ξ * g (η - ξ)) p volume ∂volume :=
    lintegral_congr_ae ((aestronglyMeasurable_convolutionIntegrand_X hf hg).prodMk_right.mono
      fun ξ hξ => (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hξ).symm)
  have hRHS_ne_top :
      (∫⁻ ξ, (∫⁻ η, (‖f ξ * g (η - ξ)‖ₑ) ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂volume)
        ≠ ∞ := by
    rw [hRHS_eq]; exact lintegral_eLpNorm_convolutionIntegrand_ne_top_X hf hg
  have hLHS_ne_top :
      (∫⁻ η, (∫⁻ ξ, ‖f ξ * g (η - ξ)‖ₑ ∂volume) ^ p.toReal ∂volume) ≠ ∞ := by
    have hpow_ne_top :
        (∫⁻ η, (∫⁻ ξ, ‖f ξ * g (η - ξ)‖ₑ ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal)
          ≠ ∞ :=
      (lt_of_le_of_lt hmink (lt_top_iff_ne_top.mpr hRHS_ne_top)).ne
    intro hA
    rw [hA, ENNReal.top_rpow_of_pos hinv0] at hpow_ne_top
    exact hpow_ne_top rfl
  have hH_lt : ∀ᵐ η ∂volume, (∫⁻ ξ, ‖f ξ * g (η - ξ)‖ₑ ∂volume) < ∞ := by
    have hpow_lt : ∀ᵐ η ∂volume,
        (∫⁻ ξ, ‖f ξ * g (η - ξ)‖ₑ ∂volume) ^ p.toReal < ∞ :=
      ae_lt_top' (hH_aemeas.pow_const p.toReal) hLHS_ne_top
    filter_upwards [hpow_lt] with η hη
    rw [lt_top_iff_ne_top] at hη ⊢
    intro hHtop
    rw [hHtop, ENNReal.top_rpow_of_pos hpr0] at hη
    exact hη rfl
  filter_upwards [hH_lt, ae_aestronglyMeasurable_convolutionIntegrand_slice_X hf hg]
    with η hHη hslice
  exact ⟨hslice, hasFiniteIntegral_iff_enorm.mpr hHη⟩

/-- **The `M008.c` deliverable -- Young's inequality `L¹ ∗ L² → L²` on `X d`.**

For `f ∈ L¹` and `g ∈ L²`, the analyst convolution `η ↦ ∫ ξ, f ξ · g (η − ξ)`:

* is well defined for a.e. `η` (each slice is integrable),
* lies in `L²`, and
* satisfies `‖f ∗ g‖_{L²} ≤ ‖f‖_{L¹} · ‖g‖_{L²}`.

**This is what puts `J_ε h_k = ϑ̂_ε ∗ S_ε a k` in `L²`**: `M008.b` supplies the kernel in `L¹`,
`M008.a` the fibre in `L²`. -/
theorem young_convolution_L2_X {f g : X d → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g 2 volume) :
    (∀ᵐ η ∂volume, Integrable (fun ξ => f ξ * g (η - ξ)) volume) ∧
    MemLp (fun η => ∫ ξ, f ξ * g (η - ξ)) 2 volume ∧
    eLpNorm (fun η => ∫ ξ, f ξ * g (η - ξ)) 2 volume
      ≤ eLpNorm f 1 volume * eLpNorm g 2 volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨hmem, hbound⟩ :=
    eLpNorm_integral_le_lintegral_eLpNorm_X (E := ℂ) (μ := (volume : Measure (X d)))
      hp1 hp_top
      (aestronglyMeasurable_convolutionIntegrand_X hf hg)
      (lintegral_eLpNorm_convolutionIntegrand_ne_top_X hf hg)
  refine ⟨ae_integrable_convolutionIntegrand_X hp1 hp_top hf hg, hmem, ?_⟩
  rwa [lintegral_eLpNorm_convolutionIntegrand_X hf.aestronglyMeasurable
    hg.aestronglyMeasurable hg.eLpNorm_ne_top] at hbound

end FieldTrace
