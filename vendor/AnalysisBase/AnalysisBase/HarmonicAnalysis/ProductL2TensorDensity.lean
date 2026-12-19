import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Product L² tensors and tensor-product density (packet `product_l2_tensor_density`)

This module builds the σ-finite tensor-product L²-density infrastructure that resolves
the `R1` tensor-L²-density gap of the mixed-Fourier isometry packet (`mixed_ft` M008.f/g).

## This milestone (M001 — S0 / `def:tensor`)

For σ-finite measures `μ`, `ν` we define the *elementary L² tensor*

```
tprodL2 f g : Lp ℂ 2 (μ.prod ν)
```

of `f : Lp ℂ 2 μ` and `g : Lp ℂ 2 ν` as the `Lp` class of the pointwise product of the
coordinate pullbacks `fun p => f p.1 * g p.2`.  The construction lifts that pointwise
bilinear map through `MemLp.toLp`; the genuine content is the membership lemma
`memLp_tprod`, proved by Tonelli (`lintegral_prod`) on the squared `enorm`
`‖f p.1‖ₑ² · ‖g p.2‖ₑ²`, which factors the L²-norm integral into the product of the two
per-factor integrals (each finite because `f`, `g ∈ L²`).

σ-finiteness is a genuine hypothesis: it powers `lintegral_prod` (Tonelli) and the
coordinate-pullback a.e.-strong-measurability, and hence the a.e.-descent that gives the
`coeFn` characterization `coeFn_tprodL2`.

Downstream milestones (M002–M013) develop the norm/inner multiplicativity, bilinearity,
the two-factor estimate, rectangle approximation, and the final density/totality theorems.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace symmDiff

namespace ProductL2TensorDensity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- **Membership lemma (S0).** The pointwise product of the coordinate pullbacks of two
`L²` functions is again `L²` on the product measure.  Proved by Tonelli: the squared
`enorm` integral factors as a product of the two per-factor squared-`enorm` integrals,
each finite because `f`, `g ∈ L²`.  σ-finiteness of `ν` is what makes `lintegral_prod`
applicable. -/
theorem memLp_tprod [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : α × β => (f : α → ℂ) p.1 * (g : β → ℂ) p.2) 2 (μ.prod ν) := by
  have hf := Lp.aestronglyMeasurable f
  have hg := Lp.aestronglyMeasurable g
  -- a.e.-strong-measurability of the product of the coordinate pullbacks
  have haesm : AEStronglyMeasurable
      (fun p : α × β => (f : α → ℂ) p.1 * (g : β → ℂ) p.2) (μ.prod ν) :=
    hf.comp_fst.mul hg.comp_snd
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) haesm]
  -- restate in non-eta form for the Tonelli computation
  show ∫⁻ z : α × β,
      ‖(f : α → ℂ) z.1 * (g : β → ℂ) z.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μ.prod ν) < ∞
  have hr0 : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal := by norm_num
  -- per-factor a.e.-measurability of the squared `enorm`
  have hfX : AEMeasurable (fun x => ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal) μ := by fun_prop
  have hgY : AEMeasurable (fun y => ‖(g : β → ℂ) y‖ₑ ^ (2 : ℝ≥0∞).toReal) ν := by fun_prop
  have hprodm : AEMeasurable
      (fun z : α × β =>
        ‖(f : α → ℂ) z.1‖ₑ ^ (2 : ℝ≥0∞).toReal * ‖(g : β → ℂ) z.2‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (μ.prod ν) := hfX.comp_fst.mul hgY.comp_snd
  -- Tonelli: factor the squared-norm integral into the two per-factor integrals
  have hval : ∫⁻ z : α × β,
        ‖(f : α → ℂ) z.1 * (g : β → ℂ) z.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μ.prod ν)
      = (∫⁻ x, ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ)
        * (∫⁻ y, ‖(g : β → ℂ) y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν) :=
    calc ∫⁻ z : α × β,
          ‖(f : α → ℂ) z.1 * (g : β → ℂ) z.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μ.prod ν)
        = ∫⁻ z : α × β,
            ‖(f : α → ℂ) z.1‖ₑ ^ (2 : ℝ≥0∞).toReal
              * ‖(g : β → ℂ) z.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μ.prod ν) := by
          refine lintegral_congr (fun z => ?_)
          rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr0]
      _ = ∫⁻ x, ∫⁻ y,
            ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal
              * ‖(g : β → ℂ) y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν ∂μ := lintegral_prod _ hprodm
      _ = ∫⁻ x, ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal
            * ∫⁻ y, ‖(g : β → ℂ) y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν ∂μ := by
          refine lintegral_congr (fun x => ?_)
          rw [lintegral_const_mul'' _ hgY]
      _ = (∫⁻ x, ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ)
            * ∫⁻ y, ‖(g : β → ℂ) y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν := by
          rw [lintegral_mul_const'' _ hfX]
  rw [hval]
  -- each per-factor integral is finite because `f`, `g ∈ L²`
  have hF : ∫⁻ x, ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      (Lp.memLp f).eLpNorm_lt_top
  have hG : ∫⁻ y, ‖(g : β → ℂ) y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      (Lp.memLp g).eLpNorm_lt_top
  exact ENNReal.mul_lt_top hF hG

/-- **Elementary L² tensor (S0 / `def:tensor`).** The `Lp ℂ 2 (μ.prod ν)` class of the
pointwise product of the coordinate pullbacks of `f` and `g`. -/
noncomputable def tprodL2 [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_tprod f g).toLp (fun p => (f : α → ℂ) p.1 * (g : β → ℂ) p.2)

/-- **`coeFn` characterization.** `tprodL2 f g` agrees a.e. with the pointwise product of
the coordinate pullbacks.  This is the working surface every later milestone uses instead
of pointwise rewriting on `Lp` classes. -/
theorem coeFn_tprodL2 [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tprodL2 f g =ᵐ[μ.prod ν] fun p => (f : α → ℂ) p.1 * (g : β → ℂ) p.2 :=
  MemLp.coeFn_toLp (memLp_tprod f g)

/-- **Inner multiplicativity (lem:tensor-norm, inner form).** The `L²` inner product of two
elementary tensors factors as the product of the per-factor inner products.  Proved by
Fubini (`integral_prod_mul`) after rewriting the integrand through the `coeFn`
characterization and the conjugate-linear-in-the-first-argument mathlib inner-product
convention (`RCLike.inner_apply'`). -/
theorem inner_tprodL2 [SigmaFinite μ] [SigmaFinite ν]
    (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    ⟪tprodL2 f g, tprodL2 f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  -- Rewrite all three inner products as integrals (RCLike instances, matching
  -- `integral_prod_mul`), fold the RHS product back into one product integral, then
  -- compare the integrands a.e. via the `coeFn` characterization.
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_tprodL2 f g, coeFn_tprodL2 f' g'] with p hp hp'
  simp only [hp, hp', RCLike.inner_apply', map_mul]
  ring

/-- **Norm multiplicativity (lem:tensor-norm).** `‖tprodL2 f g‖ = ‖f‖ * ‖g‖`.  Derived from
the inner-product identity `inner_tprodL2` specialized at `f = f'`, `g = g'` via
`inner_self_eq_norm_sq_to_K`, comparing squares of nonnegative reals. -/
theorem norm_tprodL2 [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ‖tprodL2 f g‖ = ‖f‖ * ‖g‖ := by
  have h := inner_tprodL2 f f g g
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  -- `h : (↑‖tprodL2 f g‖ : ℂ) ^ 2 = (↑‖f‖) ^ 2 * (↑‖g‖) ^ 2`
  have key : ‖tprodL2 f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    have hreal : ‖tprodL2 f g‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by exact_mod_cast h
    rw [hreal]; ring
  calc ‖tprodL2 f g‖ = Real.sqrt (‖tprodL2 f g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((‖f‖ * ‖g‖) ^ 2) := by rw [key]
    _ = ‖f‖ * ‖g‖ := Real.sqrt_sq (by positivity)

/-- **Bilinearity (left additivity, M003).** `tprodL2 (f₁ + f₂) g = tprodL2 f₁ g + tprodL2 f₂ g`.
Proved by the `coeFn` characterization `coeFn_tprodL2`, the `Lp` add lemmas, and the pullback of
`Lp.coeFn_add f₁ f₂` along the (quasi-measure-preserving) first projection. -/
theorem tprodL2_add_left [SigmaFinite μ] [SigmaFinite ν]
    (f₁ f₂ : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tprodL2 (f₁ + f₂) g = tprodL2 f₁ g + tprodL2 f₂ g := by
  apply Lp.ext
  filter_upwards [coeFn_tprodL2 (f₁ + f₂) g,
      Lp.coeFn_add (tprodL2 f₁ g) (tprodL2 f₂ g),
      coeFn_tprodL2 f₁ g, coeFn_tprodL2 f₂ g,
      (Measure.quasiMeasurePreserving_fst (ν := ν)).ae_eq (Lp.coeFn_add f₁ f₂)]
    with p hp hsum hp1 hp2 hfadd
  simp only [Function.comp_apply, Pi.add_apply] at hfadd
  rw [hp, hsum, Pi.add_apply, hp1, hp2, hfadd]
  ring

/-- **Bilinearity (right additivity, M003).** `tprodL2 f (g₁ + g₂) = tprodL2 f g₁ + tprodL2 f g₂`. -/
theorem tprodL2_add_right [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℂ 2 μ) (g₁ g₂ : Lp ℂ 2 ν) :
    tprodL2 f (g₁ + g₂) = tprodL2 f g₁ + tprodL2 f g₂ := by
  apply Lp.ext
  filter_upwards [coeFn_tprodL2 f (g₁ + g₂),
      Lp.coeFn_add (tprodL2 f g₁) (tprodL2 f g₂),
      coeFn_tprodL2 f g₁, coeFn_tprodL2 f g₂,
      (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq (Lp.coeFn_add g₁ g₂)]
    with p hp hsum hp1 hp2 hgadd
  simp only [Function.comp_apply, Pi.add_apply] at hgadd
  rw [hp, hsum, Pi.add_apply, hp1, hp2, hgadd]
  ring

/-- **Bilinearity (left `ℂ`-homogeneity, M003).** `tprodL2 (c • f) g = c • tprodL2 f g`. -/
theorem tprodL2_smul_left [SigmaFinite μ] [SigmaFinite ν]
    (c : ℂ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tprodL2 (c • f) g = c • tprodL2 f g := by
  apply Lp.ext
  filter_upwards [coeFn_tprodL2 (c • f) g,
      Lp.coeFn_smul c (tprodL2 f g), coeFn_tprodL2 f g,
      (Measure.quasiMeasurePreserving_fst (ν := ν)).ae_eq (Lp.coeFn_smul c f)]
    with p hp hsmul hpfg hfs
  simp only [Function.comp_apply] at hfs
  rw [hp, hsmul, Pi.smul_apply, hpfg, hfs]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Bilinearity (right `ℂ`-homogeneity, M003).** `tprodL2 f (c • g) = c • tprodL2 f g`. -/
theorem tprodL2_smul_right [SigmaFinite μ] [SigmaFinite ν]
    (c : ℂ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tprodL2 f (c • g) = c • tprodL2 f g := by
  apply Lp.ext
  filter_upwards [coeFn_tprodL2 f (c • g),
      Lp.coeFn_smul c (tprodL2 f g), coeFn_tprodL2 f g,
      (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq (Lp.coeFn_smul c g)]
    with p hp hsmul hpfg hgs
  simp only [Function.comp_apply] at hgs
  rw [hp, hsmul, Pi.smul_apply, hpfg, hgs]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Two-factor estimate (M004, lem:two-factor).**
`‖tprodL2 f g - tprodL2 f' g'‖ ≤ ‖f - f'‖ * ‖g‖ + ‖f'‖ * ‖g - g'‖`.
Proved from the algebraic identity `f⊗g - f'⊗g' = (f-f')⊗g + f'⊗(g-g')` (M003 left/right
additivity), the `Lp` triangle inequality (`norm_add_le`), and the M002 norm identity
`norm_tprodL2` to evaluate each summand.  The constant is `1`. -/
theorem norm_tprodL2_sub_le [SigmaFinite μ] [SigmaFinite ν]
    (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    ‖tprodL2 f g - tprodL2 f' g'‖ ≤ ‖f - f'‖ * ‖g‖ + ‖f'‖ * ‖g - g'‖ := by
  -- The bilinear telescoping identity, obtained from the M003 additivity lemmas.
  have key : tprodL2 f g - tprodL2 f' g'
      = tprodL2 (f - f') g + tprodL2 f' (g - g') := by
    have h1 : tprodL2 (f - f') g = tprodL2 f g - tprodL2 f' g := by
      have hf : f = (f - f') + f' := by abel
      have h := tprodL2_add_left (f - f') f' g
      rw [← hf] at h
      exact eq_sub_of_add_eq h.symm
    have h2 : tprodL2 f' (g - g') = tprodL2 f' g - tprodL2 f' g' := by
      have hg : g = (g - g') + g' := by abel
      have h := tprodL2_add_right f' (g - g') g'
      rw [← hg] at h
      exact eq_sub_of_add_eq h.symm
    rw [h1, h2]; abel
  rw [key]
  calc ‖tprodL2 (f - f') g + tprodL2 f' (g - g')‖
      ≤ ‖tprodL2 (f - f') g‖ + ‖tprodL2 f' (g - g')‖ := norm_add_le _ _
    _ = ‖f - f'‖ * ‖g‖ + ‖f'‖ * ‖g - g'‖ := by rw [norm_tprodL2, norm_tprodL2]

/-- **Square `L²` norm of a finite-measure indicator (helper for M005).** For
`MeasurableSet s` with `ρ s ≠ ∞`, the square of the `L²` norm of the `ℂ`-valued indicator class
`indicatorConstLp 2` of `s` is `(ρ s).toReal`.  Used per factor in `norm_sq_tprodL2_indicator`.
This is `‖𝟙_s‖² = ρ s` and needs the finite-measure hypothesis for square-integrability. -/
private theorem norm_indicatorConstLp_two_sq {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {s : Set γ} (hs : MeasurableSet s) (hρs : ρ s ≠ ∞) :
    ‖indicatorConstLp 2 hs hρs (1 : ℂ)‖ ^ 2 = (ρ s).toReal := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, measureReal_def]
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2, ← Real.rpow_natCast ((ρ s).toReal ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- **Rectangle-indicator = tensor of indicators (M005, `def:indicators`).** For
`MeasurableSet A`, `MeasurableSet B` with `μ A ≠ ∞`, `ν B ≠ ∞`, the `L²` class of the indicator
of the measurable rectangle `A ×ˢ B` equals the elementary tensor of the two factor indicators:

```
𝟙_{A ×ˢ B} = tprodL2 𝟙_A 𝟙_B   in   Lp ℂ 2 (μ.prod ν).
```

Finiteness of `μ A`, `ν B` is genuine (square-integrability of the indicators).  Proved by the
`coeFn` characterization `coeFn_tprodL2` together with the pointwise factorisation of a
product-set indicator `Set.indicator_prod_one`. -/
theorem tprodL2_indicatorConstLp [SigmaFinite μ] [SigmaFinite ν]
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hνB : ν B ≠ ∞) :
    indicatorConstLp (μ := μ.prod ν) 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμA hνB) (1 : ℂ)
      = tprodL2 (indicatorConstLp 2 hA hμA (1 : ℂ)) (indicatorConstLp 2 hB hνB (1 : ℂ)) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn
        (hs := hA.prod hB)
        (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμA hνB)
        (c := (1 : ℂ)) (p := 2),
      coeFn_tprodL2 (indicatorConstLp 2 hA hμA (1 : ℂ)) (indicatorConstLp 2 hB hνB (1 : ℂ)),
      (Measure.quasiMeasurePreserving_fst (ν := ν)).ae_eq
        (indicatorConstLp_coeFn (hs := hA) (hμs := hμA) (c := (1 : ℂ)) (p := 2)),
      (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq
        (indicatorConstLp_coeFn (hs := hB) (hμs := hνB) (c := (1 : ℂ)) (p := 2))]
    with p hp htp hpA hpB
  simp only [Function.comp_apply] at hpA hpB
  rw [hp, htp, hpA, hpB]
  have h := Set.indicator_prod_one (s := A) (t := B) (M₀ := ℂ) (i := p.1) (j := p.2)
  rw [Prod.eta] at h
  exact h

/-- **Square `L²` norm of a rectangle indicator (M005).**
`‖𝟙_{A ×ˢ B}‖² = (μ A).toReal * (ν B).toReal`, obtained from `tprodL2_indicatorConstLp`, the M002
norm multiplicativity `norm_tprodL2`, and the per-factor square-norm `norm_indicatorConstLp_two_sq`. -/
theorem norm_sq_tprodL2_indicator [SigmaFinite μ] [SigmaFinite ν]
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hνB : ν B ≠ ∞) :
    ‖indicatorConstLp (μ := μ.prod ν) 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμA hνB) (1 : ℂ)‖ ^ 2
      = (μ A).toReal * (ν B).toReal := by
  rw [tprodL2_indicatorConstLp hA hB hμA hνB, norm_tprodL2, mul_pow,
    norm_indicatorConstLp_two_sq, norm_indicatorConstLp_two_sq]

/-- **Elementary tensors of two index sets (M006).** `elementaryTensors S T` is the set of all
elementary `L²` tensors `tprodL2 a b` with `a ∈ S`, `b ∈ T`.  This is the `E_{S,T}` of the
density argument: `M006` shows its closed span absorbs every `tprodL2 f g`. -/
def elementaryTensors [SigmaFinite μ] [SigmaFinite ν]
    (S : Set (Lp ℂ 2 μ)) (T : Set (Lp ℂ 2 ν)) : Set (Lp ℂ 2 (μ.prod ν)) :=
  {x | ∃ a ∈ S, ∃ b ∈ T, x = tprodL2 a b}

/-- The right partial tensor `g ↦ tprodL2 a g` packaged as a `ℂ`-linear map, using the M003
right additivity/homogeneity lemmas.  Used to transport `span` through `Submodule.map_span`. -/
private noncomputable def tprodL2RightLM [SigmaFinite μ] [SigmaFinite ν] (a : Lp ℂ 2 μ) :
    Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun g := tprodL2 a g
  map_add' g₁ g₂ := tprodL2_add_right a g₁ g₂
  map_smul' c g := tprodL2_smul_right c a g

/-- The left partial tensor `f ↦ tprodL2 f b` packaged as a `ℂ`-linear map, using the M003
left additivity/homogeneity lemmas. -/
private noncomputable def tprodL2LeftLM [SigmaFinite μ] [SigmaFinite ν] (b : Lp ℂ 2 ν) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun f := tprodL2 f b
  map_add' f₁ f₂ := tprodL2_add_left f₁ f₂ b
  map_smul' c f := tprodL2_smul_left c f b

/-- **Bilinear span absorption (M006 algebraic core).** If `a' ∈ span ℂ S` and `b' ∈ span ℂ T`,
then `tprodL2 a' b'` lies in `span ℂ (elementaryTensors S T)`.  Proved by transporting each
`span` through the partial-tensor linear maps via `Submodule.map_span`: first expand the right
factor `b'` over `span T` (inner step, for each `a ∈ S`), then the left factor `a'` over
`span S` (outer step). -/
theorem tprodL2_mem_span_elementaryTensors [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    {a' : Lp ℂ 2 μ} {b' : Lp ℂ 2 ν}
    (ha' : a' ∈ Submodule.span ℂ S) (hb' : b' ∈ Submodule.span ℂ T) :
    tprodL2 a' b' ∈ Submodule.span ℂ (elementaryTensors S T) := by
  -- Inner step: for each `a ∈ S`, expand `b'` over `span T` through the right partial tensor.
  have inner : ∀ a ∈ S, tprodL2 a b' ∈ Submodule.span ℂ (elementaryTensors S T) := by
    intro a ha
    have hmem : tprodL2 a b' ∈ Submodule.map (tprodL2RightLM a) (Submodule.span ℂ T) :=
      Submodule.mem_map.mpr ⟨b', hb', rfl⟩
    rw [Submodule.map_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro y ⟨b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  -- Outer step: expand `a'` over `span S` through the left partial tensor.
  have hmem : tprodL2 a' b' ∈ Submodule.map (tprodL2LeftLM b') (Submodule.span ℂ S) :=
    Submodule.mem_map.mpr ⟨a', ha', rfl⟩
  rw [Submodule.map_span] at hmem
  refine (Submodule.span_le.mpr ?_) hmem
  rintro y ⟨a, ha, rfl⟩
  exact inner a ha

/-- **L3 closed span absorbs all elementary tensors (M006, `lem:span-absorb`).** If the closed
spans of `S` and `T` are everything, then every elementary tensor `tprodL2 f g` lies in the
topological closure of `span ℂ (elementaryTensors S T)`.

Proof: let `W` be that closed span.  Approximate `g` by elements of `span T`: the partial map
`h ↦ tprodL2 a' h` is continuous (M002 norm identity ⇒ bounded linear) and sends `span T` into
`W` (M006 algebraic core), so by `image_closure_subset_closure_image` it sends `closure (span T)`
into `W`; since `g ∈ closure (span T) = ⊤`, this gives `tprodL2 a' g ∈ W` for every `a' ∈ span S`.
Repeating on the left factor with the continuous map `h ↦ tprodL2 h g` and `f ∈ closure (span S)`
yields `tprodL2 f g ∈ W`. -/
theorem tprodL2_mem_topologicalClosure_span_elementaryTensors
    [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tprodL2 f g ∈ (Submodule.span ℂ (elementaryTensors S T)).topologicalClosure := by
  set W := (Submodule.span ℂ (elementaryTensors S T)).topologicalClosure with hWdef
  have hWclosed : IsClosed (W : Set (Lp ℂ 2 (μ.prod ν))) := by
    rw [hWdef]; exact Submodule.isClosed_topologicalClosure _
  -- `g` and `f` lie in the closures of the respective spans (which are everything).
  have hgcl : g ∈ closure (↑(Submodule.span ℂ T) : Set (Lp ℂ 2 ν)) := by
    rw [← Submodule.topologicalClosure_coe, hT]; exact Submodule.mem_top
  have hfcl : f ∈ closure (↑(Submodule.span ℂ S) : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, hS]; exact Submodule.mem_top
  -- For every `a' ∈ span S`, the partial tensor `tprodL2 a' g` lands in `W`.
  have claim : ∀ a' ∈ Submodule.span ℂ S, tprodL2 a' g ∈ W := by
    intro a' ha'
    have contR : Continuous (fun h : Lp ℂ 2 ν => tprodL2 a' h) :=
      ((tprodL2RightLM a').mkContinuous ‖a'‖
        (fun h => le_of_eq (norm_tprodL2 a' h))).continuous
    have himg : tprodL2 a' g ∈
        closure ((fun h : Lp ℂ 2 ν => tprodL2 a' h) '' (↑(Submodule.span ℂ T) : Set _)) :=
      image_closure_subset_closure_image contR ⟨g, hgcl, rfl⟩
    have hsub : (fun h : Lp ℂ 2 ν => tprodL2 a' h) '' (↑(Submodule.span ℂ T) : Set _)
        ⊆ (W : Set _) := by
      rintro y ⟨b', hb', rfl⟩
      exact Submodule.le_topologicalClosure _ (tprodL2_mem_span_elementaryTensors ha' hb')
    exact closure_minimal hsub hWclosed himg
  -- Outer continuity step over the left factor.
  have contL : Continuous (fun h : Lp ℂ 2 μ => tprodL2 h g) :=
    ((tprodL2LeftLM g).mkContinuous ‖g‖
      (fun h => le_of_eq (by show ‖tprodL2 h g‖ = ‖g‖ * ‖h‖; rw [norm_tprodL2]; ring))).continuous
  have himg : tprodL2 f g ∈
      closure ((fun h : Lp ℂ 2 μ => tprodL2 h g) '' (↑(Submodule.span ℂ S) : Set _)) :=
    image_closure_subset_closure_image contL ⟨f, hfcl, rfl⟩
  have hsub : (fun h : Lp ℂ 2 μ => tprodL2 h g) '' (↑(Submodule.span ℂ S) : Set _)
      ⊆ (W : Set _) := by
    rintro y ⟨a', ha', rfl⟩
    exact claim a' ha'
  exact closure_minimal hsub hWclosed himg

/-! ### M007 — measurable-rectangle set-semiring + disjointification (L4 extraction point)

This is the single documented `L4` extraction point.  Mathlib provides the abstract
`MeasureTheory.IsSetSemiring` machinery (`disjointOfUnion`, `mem_supClosure_iff`) and
`generateFrom_prod`, but no ready instance exhibiting the *measurable rectangles* as a
set-semiring.  We supply it here, identify `generateFrom` of the rectangles with the product
σ-algebra, and expose the consumable extraction lemma that turns any finite rectangle-union
(an element of `supClosure`) into a finite **disjoint** family of measurable rectangles.  The
finite-measure approximation milestone `M008` consumes the extraction lemma to disjointify the
rectangle cover produced by the symmetric-difference approximation theorem. -/

/-- **Measurable rectangles (M007).** The family of measurable product rectangles
`A ×ˢ B ⊆ α × β` with `MeasurableSet A`, `MeasurableSet B`.  This is the set-semiring `C`
generating the product σ-algebra. -/
def measurableRectangles (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    Set (Set (α × β)) :=
  {s | ∃ (A : Set α) (B : Set β), MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B}

/-- **Rectangles form a set-semiring (M007).** `measurableRectangles α β` is an
`IsSetSemiring`: it contains `∅` (`∅ = ∅ ×ˢ ∅`), is closed under intersection
(`(A×ˢB) ∩ (A'×ˢB') = (A∩A')×ˢ(B∩B')`, `Set.prod_inter_prod`), and for any two rectangles the
set difference is a finite **disjoint** union of rectangles
`(A×ˢB) \ (A'×ˢB') = (A\A')×ˢB ⊔ (A∩A')×ˢ(B\B')`.  The two diff pieces are disjoint because their
first projections `A\A'` and `A∩A'` are disjoint. -/
theorem isSetSemiring_measurableRectangles :
    IsSetSemiring (measurableRectangles α β) where
  empty_mem := ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, (Set.empty_prod).symm⟩
  inter_mem := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩
    exact ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', Set.prod_inter_prod⟩
  sdiff_eq_sUnion' := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩
    classical
    refine ⟨{(A \ A') ×ˢ B, (A ∩ A') ×ˢ (B \ B')}, ?_, ?_, ?_⟩
    · -- both diff pieces are measurable rectangles
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨A \ A', B, hA.diff hA', hB, rfl⟩
      · exact ⟨A ∩ A', B \ B', hA.inter hA', hB.diff hB', rfl⟩
    · -- pairwise disjointness of the two diff pieces
      rw [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert]
      refine ⟨Set.pairwiseDisjoint_singleton _ _, ?_⟩
      intro j hj _
      simp only [Set.mem_singleton_iff] at hj
      subst hj
      simp only [id]
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ hx hy
      simp only [Set.mem_prod, Set.mem_diff, Set.mem_inter_iff] at hx hy
      exact hx.1.2 hy.1.2
    · -- the disjoint diff decomposition as a set identity
      rw [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton]
      ext ⟨x, y⟩
      simp only [Set.mem_diff, Set.mem_prod, Set.mem_union, Set.mem_inter_iff]
      tauto

/-- **`generateFrom` of the rectangles is the product σ-algebra (M007).**  Identifies
`measurableRectangles α β` with the `Set.image2`-rectangle family of `generateFrom_prod`. -/
theorem generateFrom_measurableRectangles :
    MeasurableSpace.generateFrom (measurableRectangles α β)
      = (Prod.instMeasurableSpace : MeasurableSpace (α × β)) := by
  have hset : measurableRectangles α β
      = Set.image2 (fun s t => s ×ˢ t) {s : Set α | MeasurableSet s}
          {t : Set β | MeasurableSet t} := by
    ext s
    simp only [measurableRectangles, Set.mem_setOf_eq, Set.mem_image2]
    constructor
    · rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨A, hA, B, hB, rfl⟩
    · rintro ⟨A, hA, B, hB, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩
  rw [hset, generateFrom_prod]

/-- **L4 extraction lemma (M007).** Any element of `supClosure (measurableRectangles α β)` — a
finite union of measurable rectangles — is the union of a finite **disjoint** family of
measurable rectangles (the pieces are again products).  Proved from
`IsSetSemiring.mem_supClosure_iff`: the witnessing `Finpartition` of `s` has parts in
`measurableRectangles α β`, pairwise disjoint, with union `s`.  `M008` consumes this to convert
the symmetric-difference rectangle cover into a disjoint tensor-indicator sum. -/
theorem exists_disjoint_rectangles_of_mem_supClosure
    {s : Set (α × β)} (hs : s ∈ supClosure (measurableRectangles α β)) :
    ∃ I : Finset (Set (α × β)),
      ↑I ⊆ measurableRectangles α β ∧
      (↑I : Set (Set (α × β))).PairwiseDisjoint id ∧
      ⋃₀ ↑I = s := by
  obtain ⟨P, hP⟩ := isSetSemiring_measurableRectangles.mem_supClosure_iff.mp hs
  refine ⟨P.parts, hP, P.supIndep.pairwiseDisjoint, ?_⟩
  rw [← Finset.sup_id_set_eq_sUnion, P.sup_parts]

/-! ### M008 — finite-measure rectangle approximation (L4, `lem:finite-rect`)

Under `IsFiniteMeasure μ`, `IsFiniteMeasure ν` (genuine hypothesis — the symmetric-difference
approximation API is finite-measure only; the σ-finite bridge is `M009`), any measurable
`E ⊆ α × β` is approximated in symmetric-difference measure by a finite **disjoint** union `R`
of measurable rectangles.  The disjoint-rectangle indicator `𝟙_R` is then a finite sum of
elementary indicator tensors (M005), hence lies in the span of all elementary tensors, and the
`{-1,0,1}`-valued difference gives `‖𝟙_E - 𝟙_R‖² = (μ.prod ν)(E ∆ R) < ε`. -/

/-- **Indicator class depends only on the underlying set (M008 helper).**  Two
`indicatorConstLp` classes of equal sets coincide; the measurability/finiteness proofs are
irrelevant.  Used to transport indicators across the propositional set identities
`⋃₀ ↑∅ = ∅`, `⋃₀ ↑(insert a I) = a ∪ ⋃₀ ↑I`, and `⋃₀ ↑I = R`. -/
private theorem indicatorConstLp_congr_set {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {s t : Set γ} (hst : s = t) (hs : MeasurableSet s) (hρs : ρ s ≠ ∞)
    (ht : MeasurableSet t) (hρt : ρ t ≠ ∞) (c : ℂ) :
    indicatorConstLp 2 hs hρs c = indicatorConstLp 2 ht hρt c := by
  subst hst; rfl

/-- **Measurability of a finite rectangle-union (M008 helper).**  A finite family of measurable
rectangles has measurable union. -/
private theorem measurableSet_sUnion_of_subset_rectangles
    {I : Finset (Set (α × β))} (hI : ↑I ⊆ measurableRectangles α β) :
    MeasurableSet (⋃₀ (↑I : Set (Set (α × β)))) := by
  refine MeasurableSet.sUnion (Set.Finite.countable I.finite_toSet) (fun s hs => ?_)
  obtain ⟨A, B, hA, hB, rfl⟩ := hI hs
  exact hA.prod hB

/-- **A measurable rectangle's indicator is an elementary tensor (M008 helper).** -/
private theorem indicatorConstLp_mem_tprodSet [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set (α × β)} (hs : s ∈ measurableRectangles α β) (hmeas : MeasurableSet s) :
    indicatorConstLp 2 hmeas (measure_ne_top (μ.prod ν) s) (1 : ℂ)
      ∈ {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hs
  exact ⟨indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ),
    indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ),
    tprodL2_indicatorConstLp hA hB (measure_ne_top μ A) (measure_ne_top ν B)⟩

/-- **Disjoint rectangle-union indicator lies in the elementary-tensor span (M008 core).**  For a
finite **disjoint** family `I` of measurable rectangles, `𝟙_{⋃₀ I}` lies in the span of all
elementary tensors.  Proved by `Finset` induction: the empty union is `0`; the inductive step
splits off one rectangle via `indicatorConstLp_disjoint_union` (the new rectangle is disjoint
from the rest of the union), the split-off indicator is an elementary tensor (M005), and the
remainder is handled by the induction hypothesis. -/
private theorem indicatorConstLp_sUnion_mem_span [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (I : Finset (Set (α × β))) :
    ↑I ⊆ measurableRectangles α β →
    (↑I : Set (Set (α × β))).PairwiseDisjoint id →
    ∀ hmeas : MeasurableSet (⋃₀ (↑I : Set (Set (α × β)))),
      indicatorConstLp 2 hmeas (measure_ne_top (μ.prod ν) _) (1 : ℂ)
        ∈ Submodule.span ℂ
            {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ hmeas
    have hempty : (⋃₀ (↑(∅ : Finset (Set (α × β))) : Set (Set (α × β)))) = (∅ : Set (α × β)) := by
      simp
    rw [indicatorConstLp_congr_set hempty hmeas (measure_ne_top (μ.prod ν) _)
      MeasurableSet.empty (measure_ne_top (μ.prod ν) _) (1 : ℂ)]
    simp only [indicatorConstLp_empty]
    exact Submodule.zero_mem _
  | insert a J ha ih =>
    intro hI hdisj hmeas
    have hsub_ins : (↑J : Set (Set (α × β))) ⊆ ↑(insert a J) :=
      Finset.coe_subset.mpr (Finset.subset_insert a J)
    have hJsub : (↑J : Set (Set (α × β))) ⊆ measurableRectangles α β := hsub_ins.trans hI
    have haC : a ∈ measurableRectangles α β := hI (by simp)
    obtain ⟨A, B, hA, hB, haAB⟩ := haC
    have haMeas : MeasurableSet a := by rw [haAB]; exact hA.prod hB
    have hJmeas : MeasurableSet (⋃₀ (↑J : Set (Set (α × β)))) :=
      measurableSet_sUnion_of_subset_rectangles hJsub
    have hset : (⋃₀ (↑(insert a J) : Set (Set (α × β)))) = a ∪ ⋃₀ ↑J := by
      rw [Finset.coe_insert, Set.sUnion_insert]
    have hdisjA : Disjoint a (⋃₀ (↑J : Set (Set (α × β)))) := by
      rw [Set.disjoint_sUnion_right]
      intro t ht
      have hane : a ≠ t := by rintro rfl; exact ha (Finset.mem_coe.mp ht)
      exact hdisj (by simp) (hsub_ins ht) hane
    rw [indicatorConstLp_congr_set hset hmeas (measure_ne_top _ _)
        (haMeas.union hJmeas) (measure_ne_top _ _) 1,
      indicatorConstLp_disjoint_union haMeas hJmeas (measure_ne_top _ _)
        (measure_ne_top _ _) hdisjA 1]
    refine Submodule.add_mem _ ?_ (ih hJsub (hdisj.subset hsub_ins) hJmeas)
    exact Submodule.subset_span
      (indicatorConstLp_mem_tprodSet ⟨A, B, hA, hB, haAB⟩ haMeas)

/-- **L4 finite-measure rectangle approximation (M008, `lem:finite-rect`).**  Under finite
`μ`, `ν`: for `MeasurableSet E` and `ε > 0` there is a measurable set `R` (a finite disjoint
union of measurable rectangles) whose indicator lies in the span of all elementary tensors,
with `(μ.prod ν)(E ∆ R) < ε` and the symmetric-difference norm identity
`‖𝟙_E - 𝟙_R‖² = (μ.prod ν)(E ∆ R)`.

Proof: the finite-measure semiring approximation
`exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring` — fed the rectangle set-semiring
(M007 `isSetSemiring_measurableRectangles`), the covering witness `{univ ×ˢ univ}` (complement
null by finiteness), and `generateFrom = product σ-algebra` (M007
`generateFrom_measurableRectangles`) — yields `R ∈ supClosure C` with `(μ.prod ν)(R ∆ E) < ε`.
The M007 extraction lemma disjointifies `R` into a finite disjoint rectangle family, so
`𝟙_R` lies in the span by `indicatorConstLp_sUnion_mem_span`.  The norm identity is
`dist_indicatorConstLp_eq_norm` followed by the `{-1,0,1}`-valued square-norm
`norm_indicatorConstLp_two_sq`. -/
theorem exists_mem_span_tprod_symmDiff_lt [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (R : Set (α × β)) (hR : MeasurableSet R),
      indicatorConstLp 2 hR (measure_ne_top (μ.prod ν) R) (1 : ℂ)
          ∈ Submodule.span ℂ
              {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} ∧
        (μ.prod ν) (E ∆ R) < ε ∧
        ‖indicatorConstLp 2 hE (measure_ne_top (μ.prod ν) E) (1 : ℂ)
            - indicatorConstLp 2 hR (measure_ne_top (μ.prod ν) R) (1 : ℂ)‖ ^ 2
          = ((μ.prod ν) (E ∆ R)).toReal := by
  -- finite-measure semiring approximation
  obtain ⟨R, hR_sup, hR_lt⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (μ := μ.prod ν)
      isSetSemiring_measurableRectangles
      ⟨{Set.univ ×ˢ Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr
          ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, rfl⟩,
        by rw [Set.sUnion_singleton, Set.univ_prod_univ, Set.compl_univ, measure_empty]⟩
      generateFrom_measurableRectangles.symm hE hε
  -- disjointify into a finite disjoint rectangle family
  obtain ⟨I, hIsub, hIdisj, hIunion⟩ :=
    exists_disjoint_rectangles_of_mem_supClosure hR_sup
  have hRmeas : MeasurableSet R := hIunion ▸ measurableSet_sUnion_of_subset_rectangles hIsub
  refine ⟨R, hRmeas, ?_, ?_, ?_⟩
  · -- `𝟙_R` lies in the elementary-tensor span
    have hmem := indicatorConstLp_sUnion_mem_span (μ := μ) (ν := ν) I hIsub hIdisj
      (measurableSet_sUnion_of_subset_rectangles hIsub)
    rwa [indicatorConstLp_congr_set hIunion
      (measurableSet_sUnion_of_subset_rectangles hIsub) (measure_ne_top _ _)
      hRmeas (measure_ne_top _ _) 1] at hmem
  · -- symmetric-difference measure bound (commute the symmDiff)
    rwa [symmDiff_comm] at hR_lt
  · -- `{-1,0,1}`-valued square-norm identity
    rw [← dist_eq_norm, dist_indicatorConstLp_eq_norm]
    exact norm_indicatorConstLp_two_sq (hE.symmDiff hRmeas) (measure_ne_top _ _)

/-! ### M009 — σ-finite reduction to finite rectangles (L5, `lem:sigma-reduce`)

The finite-measure approximation `M008` is upgraded to the standing σ-finite setting.  For
`MeasurableSet E` with `(μ.prod ν) E ≠ ∞` and `ε > 0` we produce a finite-measure set `R`
whose indicator lies in the elementary-tensor span and with `‖𝟙_E - 𝟙_R‖ < ε`.

The bridge: exhaust `α × β` by the finite-measure products `αₙ ×ˢ βₙ`
(`spanningSets μ`/`spanningSets ν`).  Dominated convergence (`tendsto_measure_iInter_atTop`)
gives a stage `n` with `‖𝟙_E - 𝟙_{Eₙ}‖ < ε/2` for `Eₙ = E ∩ (αₙ ×ˢ βₙ)`.  Inside the finite
restricted measure `(μ.prod ν).restrict (αₙ ×ˢ βₙ)` the mathlib symmetric-difference
approximation (the same machinery `M008` uses) and the `M007` disjointification produce a finite
disjoint rectangle union `R₀`; truncating to `αₙ ×ˢ βₙ` keeps the rectangle factors finite, so the
ambient indicator of `R₀ ∩ (αₙ ×ˢ βₙ)` is a genuine elementary-tensor span element.  Because the
symmetric difference lives inside `αₙ ×ˢ βₙ`, the restricted and ambient measures of
`Eₙ ∆ R` agree (`Measure.restrict_apply`), giving `‖𝟙_{Eₙ} - 𝟙_R‖ < ε/2`; the triangle
inequality closes it. -/

/-- **Indicator-difference norm from a symmetric-difference bound (M009 helper).**  If the
product measure of the symmetric difference `P ∆ Q` is `< ENNReal.ofReal (c ^ 2)` (with `0 ≤ c`),
then the `L²` distance of the two `{-1,0,1}`-valued indicators is `< c`.  Combines the
`dist_indicatorConstLp_eq_norm` identity with the `norm_indicatorConstLp_two_sq` square-norm. -/
private theorem norm_indicatorConstLp_sub_lt [SigmaFinite μ] [SigmaFinite ν]
    {P Q : Set (α × β)} (hP : MeasurableSet P) (hPfin : (μ.prod ν) P ≠ ∞)
    (hQ : MeasurableSet Q) (hQfin : (μ.prod ν) Q ≠ ∞)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : (μ.prod ν) (P ∆ Q) < ENNReal.ofReal (c ^ 2)) :
    ‖indicatorConstLp (μ := μ.prod ν) 2 hP hPfin (1 : ℂ)
        - indicatorConstLp 2 hQ hQfin (1 : ℂ)‖ < c := by
  have hPQfin : (μ.prod ν) (P ∆ Q) ≠ ∞ := (hbound.trans ENNReal.ofReal_lt_top).ne
  have hnsq : ‖indicatorConstLp (μ := μ.prod ν) 2 hP hPfin (1 : ℂ)
        - indicatorConstLp 2 hQ hQfin (1 : ℂ)‖ ^ 2
      = ((μ.prod ν) (P ∆ Q)).toReal := by
    rw [← dist_eq_norm, dist_indicatorConstLp_eq_norm]
    exact norm_indicatorConstLp_two_sq (hP.symmDiff hQ) hPQfin
  have htoReal : ((μ.prod ν) (P ∆ Q)).toReal < c ^ 2 := by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ c ^ 2)]
    exact (ENNReal.toReal_lt_toReal hPQfin ENNReal.ofReal_ne_top).mpr hbound
  exact lt_of_pow_lt_pow_left₀ 2 hc (by rw [hnsq]; exact htoReal)

/-- **A finite-measure rectangle's indicator is an elementary tensor (M009 helper, σ-finite).**
The σ-finite analogue of `indicatorConstLp_mem_tprodSet`: the per-factor finiteness `μ A ≠ ∞`,
`ν B ≠ ∞` is carried explicitly (it is no longer free, as the ambient measures are only
σ-finite). -/
private theorem indicatorConstLp_mem_tprodSet_fin [SigmaFinite μ] [SigmaFinite ν]
    {s : Set (α × β)}
    (hs : ∃ (A : Set α) (B : Set β),
      MeasurableSet A ∧ MeasurableSet B ∧ μ A ≠ ∞ ∧ ν B ≠ ∞ ∧ s = A ×ˢ B)
    (hmeas : MeasurableSet s) (hfin : (μ.prod ν) s ≠ ∞) :
    indicatorConstLp 2 hmeas hfin (1 : ℂ)
      ∈ {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} := by
  obtain ⟨A, B, hA, hB, hμA, hνB, rfl⟩ := hs
  exact ⟨indicatorConstLp 2 hA hμA (1 : ℂ), indicatorConstLp 2 hB hνB (1 : ℂ),
    tprodL2_indicatorConstLp hA hB hμA hνB⟩

/-- **Disjoint finite-measure rectangle-union indicator lies in the elementary-tensor span
(M009 helper, σ-finite).**  The σ-finite analogue of `indicatorConstLp_sUnion_mem_span`: each
rectangle is required to have finite per-factor measure, and the elementary-tensor identity is
supplied by the public σ-finite `tprodL2_indicatorConstLp`.  Proved by `Finset` induction,
splitting one rectangle via `indicatorConstLp_disjoint_union`. -/
private theorem indicatorConstLp_sUnion_mem_span_finRect [SigmaFinite μ] [SigmaFinite ν]
    (I : Finset (Set (α × β))) :
    (↑I : Set (Set (α × β))) ⊆
        {s | ∃ (A : Set α) (B : Set β),
          MeasurableSet A ∧ MeasurableSet B ∧ μ A ≠ ∞ ∧ ν B ≠ ∞ ∧ s = A ×ˢ B} →
    (↑I : Set (Set (α × β))).PairwiseDisjoint id →
    ∀ hmeas : MeasurableSet (⋃₀ (↑I : Set (Set (α × β)))),
    ∀ hfin : (μ.prod ν) (⋃₀ (↑I : Set (Set (α × β)))) ≠ ∞,
      indicatorConstLp 2 hmeas hfin (1 : ℂ)
        ∈ Submodule.span ℂ
            {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ hmeas hfin
    have hempty : (⋃₀ (↑(∅ : Finset (Set (α × β))) : Set (Set (α × β)))) = (∅ : Set (α × β)) := by
      simp
    rw [indicatorConstLp_congr_set hempty hmeas hfin MeasurableSet.empty (by simp) (1 : ℂ)]
    simp only [indicatorConstLp_empty]
    exact Submodule.zero_mem _
  | insert a J ha ih =>
    intro hI hdisj hmeas hfin
    have hsub_ins : (↑J : Set (Set (α × β))) ⊆ ↑(insert a J) :=
      Finset.coe_subset.mpr (Finset.subset_insert a J)
    have hJsub : (↑J : Set (Set (α × β))) ⊆
        {s | ∃ (A : Set α) (B : Set β),
          MeasurableSet A ∧ MeasurableSet B ∧ μ A ≠ ∞ ∧ ν B ≠ ∞ ∧ s = A ×ˢ B} :=
      hsub_ins.trans hI
    have haC : a ∈ {s | ∃ (A : Set α) (B : Set β),
        MeasurableSet A ∧ MeasurableSet B ∧ μ A ≠ ∞ ∧ ν B ≠ ∞ ∧ s = A ×ˢ B} := hI (by simp)
    obtain ⟨A, B, hA, hB, hμA, hνB, haAB⟩ := haC
    have haMeas : MeasurableSet a := by rw [haAB]; exact hA.prod hB
    have hJmeas : MeasurableSet (⋃₀ (↑J : Set (Set (α × β)))) := by
      refine MeasurableSet.sUnion (Set.Finite.countable J.finite_toSet) (fun t ht => ?_)
      obtain ⟨A', B', hA', hB', _, _, rfl⟩ := hJsub ht
      exact hA'.prod hB'
    have hset : (⋃₀ (↑(insert a J) : Set (Set (α × β)))) = a ∪ ⋃₀ ↑J := by
      rw [Finset.coe_insert, Set.sUnion_insert]
    have hfin' : (μ.prod ν) (a ∪ ⋃₀ (↑J : Set (Set (α × β)))) ≠ ∞ := by rwa [hset] at hfin
    have hμa : (μ.prod ν) a ≠ ∞ := ne_top_of_le_ne_top hfin' (measure_mono Set.subset_union_left)
    have hμJ : (μ.prod ν) (⋃₀ (↑J : Set (Set (α × β)))) ≠ ∞ :=
      ne_top_of_le_ne_top hfin' (measure_mono Set.subset_union_right)
    have hdisjA : Disjoint a (⋃₀ (↑J : Set (Set (α × β)))) := by
      rw [Set.disjoint_sUnion_right]
      intro t ht
      have hane : a ≠ t := by rintro rfl; exact ha (Finset.mem_coe.mp ht)
      exact hdisj (by simp) (hsub_ins ht) hane
    rw [indicatorConstLp_congr_set hset hmeas hfin (haMeas.union hJmeas) hfin' (1 : ℂ),
      indicatorConstLp_disjoint_union haMeas hJmeas hμa hμJ hdisjA (1 : ℂ)]
    refine Submodule.add_mem _ ?_ (ih hJsub (hdisj.subset hsub_ins) hJmeas hμJ)
    exact Submodule.subset_span
      (indicatorConstLp_mem_tprodSet_fin ⟨A, B, hA, hB, hμA, hνB, haAB⟩ haMeas hμa)

/-- **L5 σ-finite reduction (M009, `lem:sigma-reduce`).**  Under the standing σ-finiteness: for a
measurable set `E` with `(μ.prod ν) E ≠ ∞` and `ε > 0`, there is a finite-measure set `R` whose
indicator lies in the span of all elementary tensors and with `‖𝟙_E - 𝟙_R‖ < ε`.

Proof: exhaust by `spanningSets`, choose a stage `n` with `‖𝟙_E - 𝟙_{Eₙ}‖ < ε/2` via
`tendsto_measure_iInter_atTop`; run the mathlib finite-measure rectangle approximation
`exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring` inside the finite restricted product
measure; disjointify with `M007`; truncate the cover to `αₙ ×ˢ βₙ` so the rectangle factors stay
finite (`indicatorConstLp_sUnion_mem_span_finRect`); transport the symmetric-difference measure
back to the ambient measure (`Measure.restrict_apply`); triangle inequality. -/
theorem exists_mem_span_tprod_norm_sub_lt [SigmaFinite μ] [SigmaFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E) (hEfin : (μ.prod ν) E ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Set (α × β)) (hR : MeasurableSet R) (hRfin : (μ.prod ν) R ≠ ∞),
      indicatorConstLp 2 hR hRfin (1 : ℂ)
          ∈ Submodule.span ℂ
              {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} ∧
        ‖indicatorConstLp 2 hE hEfin (1 : ℂ)
            - indicatorConstLp 2 hR hRfin (1 : ℂ)‖ < ε := by
  classical
  have hcnonneg : (0 : ℝ) ≤ ε / 2 := by linarith
  have hc2pos : (0 : ℝ) < (ε / 2) ^ 2 := pow_pos (by linarith) 2
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_pos.mpr hc2pos
  -- DCT: exhaust by the finite-measure spanning products
  set g : ℕ → Set (α × β) :=
    fun n => E ∩ (spanningSets μ n ×ˢ spanningSets ν n)ᶜ with hg
  have hgmeas : ∀ n, MeasurableSet (g n) := fun n =>
    hE.inter ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)).compl
  have hganti : Antitone g := by
    intro p q hpq
    simp only [hg]
    apply Set.inter_subset_inter_right
    apply Set.compl_subset_compl.mpr
    exact Set.prod_mono (monotone_spanningSets μ hpq) (monotone_spanningSets ν hpq)
  have hgint : ⋂ n, g n = ∅ := by
    have hUnion : ⋃ n, (spanningSets μ n ×ˢ spanningSets ν n) = Set.univ := by
      rw [Set.iUnion_prod_of_monotone (monotone_spanningSets μ) (monotone_spanningSets ν),
        iUnion_spanningSets, iUnion_spanningSets, Set.univ_prod_univ]
    calc ⋂ n, g n
        = E ∩ ⋂ n, (spanningSets μ n ×ˢ spanningSets ν n)ᶜ := by
          simp only [hg]; exact (Set.inter_iInter _ _).symm
      _ = E ∩ (⋃ n, (spanningSets μ n ×ˢ spanningSets ν n))ᶜ := by rw [Set.compl_iUnion]
      _ = ∅ := by rw [hUnion, Set.compl_univ, Set.inter_empty]
  have hgfin : ∃ i, (μ.prod ν) (g i) ≠ ∞ := by
    refine ⟨0, ne_top_of_le_ne_top hEfin (measure_mono ?_)⟩
    simp only [hg]; exact Set.inter_subset_left
  have htend : Filter.Tendsto ((μ.prod ν) ∘ g) Filter.atTop
      (nhds ((μ.prod ν) (⋂ n, g n))) :=
    tendsto_measure_iInter_atTop (fun n => (hgmeas n).nullMeasurableSet) hganti hgfin
  rw [hgint, measure_empty] at htend
  obtain ⟨n, hn⟩ := (htend.eventually_lt_const hδpos).exists
  simp only [Function.comp_apply, hg] at hn
  -- the chosen finite-measure stage
  set α₀ := spanningSets μ n with hα₀
  set β₀ := spanningSets ν n with hβ₀
  have hmα : MeasurableSet α₀ := by rw [hα₀]; exact measurableSet_spanningSets μ n
  have hmβ : MeasurableSet β₀ := by rw [hβ₀]; exact measurableSet_spanningSets ν n
  have hfα : μ α₀ ≠ ∞ := by rw [hα₀]; exact (measure_spanningSets_lt_top μ n).ne
  have hfβ : ν β₀ ≠ ∞ := by rw [hβ₀]; exact (measure_spanningSets_lt_top ν n).ne
  have hsmeas : MeasurableSet (α₀ ×ˢ β₀) := hmα.prod hmβ
  have hμνs : (μ.prod ν) (α₀ ×ˢ β₀) ≠ ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hfα hfβ
  set Eₙ := E ∩ (α₀ ×ˢ β₀) with hEₙ
  have hEₙmeas : MeasurableSet Eₙ := by rw [hEₙ]; exact hE.inter hsmeas
  have hEₙfin : (μ.prod ν) Eₙ ≠ ∞ := by
    rw [hEₙ]; exact ne_top_of_le_ne_top hEfin (measure_mono Set.inter_subset_left)
  -- finite-measure rectangle approximation inside the restricted (finite) product measure
  haveI : IsFiniteMeasure ((μ.prod ν).restrict (α₀ ×ˢ β₀)) :=
    isFiniteMeasure_restrict.mpr hμνs
  obtain ⟨R, hR_sup, hR_lt⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
      (μ := (μ.prod ν).restrict (α₀ ×ˢ β₀))
      isSetSemiring_measurableRectangles
      ⟨{Set.univ ×ˢ Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr
          ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, rfl⟩,
        by rw [Set.sUnion_singleton, Set.univ_prod_univ, Set.compl_univ, measure_empty]⟩
      generateFrom_measurableRectangles.symm hEₙmeas hδpos
  -- disjointify into a finite disjoint rectangle family
  obtain ⟨I, hIsub, hIdisj, hIunion⟩ := exists_disjoint_rectangles_of_mem_supClosure hR_sup
  have hRmeas : MeasurableSet R :=
    hIunion ▸ measurableSet_sUnion_of_subset_rectangles hIsub
  have hTmeas : MeasurableSet (R ∩ (α₀ ×ˢ β₀)) := hRmeas.inter hsmeas
  have hTfin : (μ.prod ν) (R ∩ (α₀ ×ˢ β₀)) ≠ ∞ :=
    ne_top_of_le_ne_top hμνs (measure_mono Set.inter_subset_right)
  -- truncate the cover to `α₀ ×ˢ β₀`: the rectangle factors stay finite
  set I' : Finset (Set (α × β)) := I.image (fun r => r ∩ (α₀ ×ˢ β₀)) with hI'def
  have hI'sub : (↑I' : Set (Set (α × β))) ⊆
      {s | ∃ (A : Set α) (B : Set β),
        MeasurableSet A ∧ MeasurableSet B ∧ μ A ≠ ∞ ∧ ν B ≠ ∞ ∧ s = A ×ˢ B} := by
    rw [hI'def, Finset.coe_image]
    rintro _ ⟨r₀, hr₀, rfl⟩
    obtain ⟨A, B, hA, hB, rfl⟩ := hIsub hr₀
    exact ⟨A ∩ α₀, B ∩ β₀, hA.inter hmα, hB.inter hmβ,
      ne_top_of_le_ne_top hfα (measure_mono Set.inter_subset_right),
      ne_top_of_le_ne_top hfβ (measure_mono Set.inter_subset_right), Set.prod_inter_prod⟩
  have hI'disj : (↑I' : Set (Set (α × β))).PairwiseDisjoint id := by
    rw [hI'def, Finset.coe_image]
    rintro _ ⟨x₀, hx₀, rfl⟩ _ ⟨y₀, hy₀, rfl⟩ hxy
    have hne : x₀ ≠ y₀ := fun h => hxy (by rw [h])
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hIdisj hx₀ hy₀ hne)
  have hI'union : ⋃₀ (↑I' : Set (Set (α × β))) = R ∩ (α₀ ×ˢ β₀) := by
    rw [hI'def, Finset.coe_image, ← hIunion]
    ext x
    constructor
    · rintro ⟨t, ⟨r₀, hr₀, rfl⟩, hxt⟩
      exact ⟨⟨r₀, hr₀, hxt.1⟩, hxt.2⟩
    · rintro ⟨⟨r₀, hr₀, hxr₀⟩, hxs⟩
      exact ⟨r₀ ∩ (α₀ ×ˢ β₀), ⟨r₀, hr₀, rfl⟩, ⟨hxr₀, hxs⟩⟩
  -- the truncated cover's indicator is an elementary-tensor span element
  have hspan : indicatorConstLp 2 hTmeas hTfin (1 : ℂ)
      ∈ Submodule.span ℂ
          {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} := by
    have hUmeas : MeasurableSet (⋃₀ (↑I' : Set (Set (α × β)))) := by rw [hI'union]; exact hTmeas
    have hUfin : (μ.prod ν) (⋃₀ (↑I' : Set (Set (α × β)))) ≠ ∞ := by rw [hI'union]; exact hTfin
    have hmem := indicatorConstLp_sUnion_mem_span_finRect I' hI'sub hI'disj hUmeas hUfin
    rwa [indicatorConstLp_congr_set hI'union hUmeas hUfin hTmeas hTfin (1 : ℂ)] at hmem
  -- measure transport: the symmetric difference stays inside `α₀ ×ˢ β₀`
  have hmeasRsymm : MeasurableSet (R ∆ Eₙ) := hRmeas.symmDiff hEₙmeas
  have hsetid : Eₙ ∆ (R ∩ (α₀ ×ˢ β₀)) = (R ∆ Eₙ) ∩ (α₀ ×ˢ β₀) := by
    rw [hEₙ]; ext x
    simp only [Set.mem_symmDiff, Set.mem_inter_iff]
    tauto
  have hbound_T : (μ.prod ν) (Eₙ ∆ (R ∩ (α₀ ×ˢ β₀))) < ENNReal.ofReal ((ε / 2) ^ 2) := by
    rw [hsetid, ← Measure.restrict_apply hmeasRsymm]; exact hR_lt
  have hEdiff : E ∆ Eₙ = E ∩ (α₀ ×ˢ β₀)ᶜ := by
    rw [hEₙ]; ext x
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hbound_E : (μ.prod ν) (E ∆ Eₙ) < ENNReal.ofReal ((ε / 2) ^ 2) := by
    rw [hEdiff]; exact hn
  -- assemble via the triangle inequality
  refine ⟨R ∩ (α₀ ×ˢ β₀), hTmeas, hTfin, hspan, ?_⟩
  have h1 : ‖indicatorConstLp 2 hE hEfin (1 : ℂ) - indicatorConstLp 2 hEₙmeas hEₙfin (1 : ℂ)‖
      < ε / 2 :=
    norm_indicatorConstLp_sub_lt hE hEfin hEₙmeas hEₙfin hcnonneg hbound_E
  have h2 : ‖indicatorConstLp 2 hEₙmeas hEₙfin (1 : ℂ) - indicatorConstLp 2 hTmeas hTfin (1 : ℂ)‖
      < ε / 2 :=
    norm_indicatorConstLp_sub_lt hEₙmeas hEₙfin hTmeas hTfin hcnonneg hbound_T
  have key : indicatorConstLp 2 hE hEfin (1 : ℂ) - indicatorConstLp 2 hTmeas hTfin (1 : ℂ)
      = (indicatorConstLp 2 hE hEfin (1 : ℂ) - indicatorConstLp 2 hEₙmeas hEₙfin (1 : ℂ))
        + (indicatorConstLp 2 hEₙmeas hEₙfin (1 : ℂ) - indicatorConstLp 2 hTmeas hTfin (1 : ℂ)) := by
    abel
  rw [key]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-! ### M010 — elementary tensors dense in `H` (L6, `thm:elementary-dense`)

The σ-finite reduction `M009` is upgraded to the totality statement: the closed span of all
elementary tensors is everything.  Let `W` be that closed span.  Finite-measure indicators lie in
`W` (their `L²` approximants are in the open span, by `M009`); since `W` is a `ℂ`-submodule it
absorbs constant multiples and finite sums, hence every `Lp` simple function lies in `W`.  Mathlib's
`Lp.induction` (simple functions are dense and `W` is closed) then gives `W = ⊤`. -/

/-- **Scaling a constant indicator (M010 helper).**  An `ℂ`-valued constant indicator class is the
scalar multiple of the `1`-valued one: `𝟙_s^{(c)} = c • 𝟙_s^{(1)}`.  Proved pointwise through the
`indicatorConstLp` `coeFn` characterization and `Set.indicator` linearity.  Reduces the general
constant in `Lp.induction` to the unit constant handled by `M009`. -/
private theorem indicatorConstLp_eq_smul {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {s : Set γ} (hs : MeasurableSet s) (hρs : ρ s ≠ ∞) (c : ℂ) :
    indicatorConstLp 2 hs hρs c = c • indicatorConstLp 2 hs hρs (1 : ℂ) := by
  have e1 : ⇑(indicatorConstLp 2 hs hρs c) =ᵐ[ρ] s.indicator (fun _ => c) :=
    indicatorConstLp_coeFn
  have e2 : ⇑(indicatorConstLp 2 hs hρs (1 : ℂ)) =ᵐ[ρ] s.indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [e1, e2, Lp.coeFn_smul c (indicatorConstLp 2 hs hρs (1 : ℂ))]
    with x hx hone hsmul
  rw [hx, hsmul, Pi.smul_apply, hone, smul_eq_mul]
  by_cases hxs : x ∈ s
  · simp [Set.indicator_of_mem hxs]
  · simp [Set.indicator_of_notMem hxs]

/-- **Finite-measure indicator lies in the closed elementary-tensor span (M010 helper).**  For
`MeasurableSet s` with `(μ.prod ν) s ≠ ∞`, the unit indicator `𝟙_s` lies in the topological closure
of the elementary-tensor span.  Immediate from the `M009` σ-finite reduction
`exists_mem_span_tprod_norm_sub_lt` (which produces span members arbitrarily close to `𝟙_s`) via
`Metric.mem_closure_iff` and `Submodule.topologicalClosure_coe`. -/
private theorem indicatorConstLp_one_mem_span_closure [SigmaFinite μ] [SigmaFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (hfin : (μ.prod ν) s ≠ ∞) :
    indicatorConstLp 2 hs hfin (1 : ℂ)
      ∈ (Submodule.span ℂ
          {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g}
        ).topologicalClosure := by
  set S := {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} with hS
  have hmem : indicatorConstLp 2 hs hfin (1 : ℂ)
      ∈ closure (↑(Submodule.span ℂ S) : Set (Lp ℂ 2 (μ.prod ν))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R, hR, hRfin, hspan, hlt⟩ := exists_mem_span_tprod_norm_sub_lt hs hfin hε
    exact ⟨indicatorConstLp 2 hR hRfin (1 : ℂ), hspan, by rw [dist_eq_norm]; exact hlt⟩
  rwa [← Submodule.topologicalClosure_coe] at hmem

/-- **L6 elementary tensors dense in `H` (M010, `thm:elementary-dense`).**  Under the standing
σ-finiteness, the topological closure of the span of *all* elementary tensors `tprodL2 f g` is the
whole space `Lp ℂ 2 (μ.prod ν)`.

Proof: let `W` be that closed span.  By `Lp.induction` it suffices to show every `Lp` simple function
lies in `W`: each finite-measure constant indicator `c • 𝟙_s` lies in `W` (the `1`-valued indicator
is in `W` by `indicatorConstLp_one_mem_span_closure`/`M009`, and `W` is a `ℂ`-submodule), `W` is
closed under addition, and `W` is closed (`Submodule.isClosed_topologicalClosure`). -/
theorem span_tprod_topologicalClosure_eq_top [SigmaFinite μ] [SigmaFinite ν] :
    (Submodule.span ℂ
        {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g}
      ).topologicalClosure = ⊤ := by
  set S := {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g} with hS
  set W := (Submodule.span ℂ S).topologicalClosure with hW
  rw [Submodule.eq_top_iff']
  refine Lp.induction (p := 2) (by norm_num) (fun f => f ∈ W) ?_ ?_ ?_
  · -- constant-indicator step: reduce to the unit indicator handled by `M009`
    intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst, indicatorConstLp_eq_smul]
    exact Submodule.smul_mem W c (indicatorConstLp_one_mem_span_closure hs hμs.ne)
  · -- additivity: `W` is a submodule
    intro f g _ _ _ hfW hgW
    exact W.add_mem hfW hgW
  · -- `W` is closed
    exact Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)

/-! ### M011 — MR1 main density theorem (`thm:tensor-density`)

The primary packet deliverable.  Combine the two strands: `M006` (L3) shows the closed span of
`elementaryTensors S T` contains every elementary tensor `tprodL2 f g`; `M010` (L6) shows the closed
span of *all* elementary tensors is everything.  Closedness of the `M006` span then forces it to
contain the `M010` closure, i.e. all of `Lp ℂ 2 (μ.prod ν)`. -/

/-- **MR1 main density theorem (M011, `thm:tensor-density`).**  If the closed spans of `S` and `T`
are everything, then the closed span of `elementaryTensors S T` is everything.

Proof: let `W = (span (elementaryTensors S T)).topologicalClosure`, which is closed.  By `M006`
every elementary tensor `tprodL2 f g` lies in `W`, so the *whole* elementary-tensor set sits inside
`W`; since `W` is a submodule, `span` of that set is `≤ W`, and since `W` is closed,
`Submodule.topologicalClosure_minimal` pushes its closure into `W` as well.  That closure is `⊤` by
`M010` (`span_tprod_topologicalClosure_eq_top`), hence `⊤ ≤ W`, i.e. `W = ⊤`. -/
theorem tensor_span_dense [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤) :
    (Submodule.span ℂ (elementaryTensors S T)).topologicalClosure = ⊤ := by
  set W := (Submodule.span ℂ (elementaryTensors S T)).topologicalClosure with hWdef
  -- `W` is closed (it is a topological closure).
  have hWclosed : IsClosed (W : Set (Lp ℂ 2 (μ.prod ν))) := by
    rw [hWdef]; exact Submodule.isClosed_topologicalClosure _
  -- M006 (L3): every elementary tensor `tprodL2 f g` lies in `W`.
  have hSall : {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g}
      ⊆ (W : Set (Lp ℂ 2 (μ.prod ν))) := by
    rintro x ⟨f, g, rfl⟩
    exact tprodL2_mem_topologicalClosure_span_elementaryTensors hS hT f g
  -- Hence the span of all elementary tensors is `≤ W`, and so is its (closed) closure.
  have hspan_le :
      Submodule.span ℂ {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g}
        ≤ W := Submodule.span_le.mpr hSall
  have hclo_le :
      (Submodule.span ℂ {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g}
        ).topologicalClosure ≤ W :=
    Submodule.topologicalClosure_minimal _ hspan_le hWclosed
  -- M010 (L6): that closure is `⊤`, so `⊤ ≤ W`, i.e. `W = ⊤`.
  rw [span_tprod_topologicalClosure_eq_top] at hclo_le
  exact top_le_iff.mp hclo_le

/-! ### M012 — MR2 totality wrapper + `DenseRange` corollary (`cor:hilbert-basis-totality`)

The orthogonality/totality face of the density theorem.  `M011` (`tensor_span_dense`) exposes the
closed-span-`⊤` form; here we expose the equivalent orthogonal-complement form
`(span (elementaryTensors S T))ᗮ = ⊥` (via `Submodule.topologicalClosure_eq_top_iff`, valid because
the ambient `Lp ℂ 2 (μ.prod ν)` is complete), the totality statement `tensor_total` (a vector
orthogonal to every elementary tensor is zero), and the density corollaries (`Dense` of the span
carrier and the `DenseRange` of its subtype embedding) for downstream consumers that prefer a
topological shape.  Per Q8 the two faces are both exposed because the two downstream milestones use
different shapes; the orthogonality set is convention-independent. -/

/-- **MR2 orthogonal-complement form (M012).**  If the closed spans of `S` and `T` are everything,
the orthogonal complement of `span ℂ (elementaryTensors S T)` is trivial.  Immediate from `M011`
(`tensor_span_dense`) through `Submodule.topologicalClosure_eq_top_iff` (the ambient `L²` space is
complete). -/
theorem span_elementaryTensors_orthogonal_eq_bot [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤) :
    (Submodule.span ℂ (elementaryTensors S T))ᗮ = ⊥ :=
  Submodule.topologicalClosure_eq_top_iff.mp (tensor_span_dense hS hT)

/-- **MR2 totality (M012, `cor:hilbert-basis-totality`).**  If the closed spans of `S` and `T` are
everything, then a vector `F` orthogonal to every elementary tensor `tprodL2 a b` (`a ∈ S`,
`b ∈ T`) is zero.

Proof: orthogonality to the generators extends, by (semi)linearity of `⟪·, F⟫` along the span
(`Submodule.span_induction`), to `F ∈ (span (elementaryTensors S T))ᗮ`; that complement is `⊥` by
`span_elementaryTensors_orthogonal_eq_bot`, so `F = 0`. -/
theorem tensor_total [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤)
    {F : Lp ℂ 2 (μ.prod ν)}
    (h : ∀ a ∈ S, ∀ b ∈ T, ⟪tprodL2 a b, F⟫_ℂ = 0) :
    F = 0 := by
  -- `F` is orthogonal to the whole span: extend orthogonality from the generators along `span`.
  have hF : F ∈ (Submodule.span ℂ (elementaryTensors S T))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact h a ha b hb
    | zero => simp
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ih => rw [inner_smul_left, ih, mul_zero]
  -- The orthogonal complement is trivial (M011 via the orthogonal form), so `F = 0`.
  rw [span_elementaryTensors_orthogonal_eq_bot hS hT] at hF
  simpa using hF

/-- **Density corollary (M012).**  The carrier of `span ℂ (elementaryTensors S T)` is dense in
`Lp ℂ 2 (μ.prod ν)` whenever the closed spans of `S` and `T` are everything.  Restatement of `M011`
as a topological-density fact via `Submodule.dense_iff_topologicalClosure_eq_top`. -/
theorem dense_span_elementaryTensors [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤) :
    Dense (↑(Submodule.span ℂ (elementaryTensors S T)) : Set (Lp ℂ 2 (μ.prod ν))) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (tensor_span_dense hS hT)

/-- **`DenseRange` corollary (M012).**  The subtype embedding of `span ℂ (elementaryTensors S T)`
into `Lp ℂ 2 (μ.prod ν)` has dense range — the topological shape preferred by a downstream
Hilbert-basis/totality consumer.  Immediate from `dense_span_elementaryTensors` since the range of
the subtype is exactly the span's carrier. -/
theorem denseRange_subtype_span_elementaryTensors [SigmaFinite μ] [SigmaFinite ν]
    {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤) :
    DenseRange ⇑(Submodule.span ℂ (elementaryTensors S T)).subtype := by
  show Dense (Set.range ⇑(Submodule.span ℂ (elementaryTensors S T)).subtype)
  have hr : Set.range ⇑(Submodule.span ℂ (elementaryTensors S T)).subtype
      = (↑(Submodule.span ℂ (elementaryTensors S T)) : Set (Lp ℂ 2 (μ.prod ν))) := by
    ext x; simp [Submodule.coe_subtype]
  rw [hr]
  exact dense_span_elementaryTensors hS hT

end ProductL2TensorDensity
