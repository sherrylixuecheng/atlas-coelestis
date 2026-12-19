import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TorusBox
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.CoeffIntegral
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.Gevrey

/-!
# The source-normalized mixed coefficient, and the balanced Plancherel identity

Blueprint item 24 — tex B **Defs 1/2/3** and tex B **Def 12** (dilated), plus the optional
cluster **O1** (the weight-dilation ledger).  This is the *firewall bridge*: it lets every
downstream consumer keep the source `.tex`'s own `(2π)^{n-d}` conventions while the whole
cylinder-Fourier foundation (items 1–23) stays in Mathlib's mass-1/unitary normalization with
Plancherel constant `1`.

## The `(2π)` dilation ledger — read this before using anything in `SourceNormalized/`

Audit finding **A1** established that the source's velocity transform `e^{-i v·η}` and Mathlib's
`𝓕` (kernel `e^{-2πi⟪v,η⟫}`) are **not** related by a scalar: they differ by a *dilation of the
frequency variable*.  The one identity this whole subdirectory is organized around is

`f̂_tex (k, η) = (Fcyl d n F) (k, (2π)⁻¹ • η)`,  equivalently
`(Fcyl d n F) (k, ξ) = f̂_tex (k, (2π) • ξ)`,

which is the defining equation of `srcCoeff` (item 24.10).  Three consequences, in increasing
order of how easy they are to get wrong.

1. **Pointwise it costs nothing.**  `fourier_apply_inv_twoPi_smul` (item 24.12) says
   `𝓕 g ((2π)⁻¹ • η) = ∫ v, e^{-i⟪v,η⟫} g v` — an identity of numbers at a *fixed* frequency, with
   no constant.  This is why the pointwise statements of `SourceNormalized/Restriction.lean` and
   `SourceNormalized/Shear.lean` (tex B Thms 9/10) carry **no** `(2π)`-factor at all, exactly as
   the source claims.
2. **Under an `η`-integral it costs `(2π)^n`, once.**  `lintegral_comp_inv_twoPi_smul` (item 24.12)
   is the Jacobian.  Composed with the position bridge's `(2π)^{-d}`
   (`Internal.TorusBox.map_boxToTorus_boxMeasure`, item 24.1) this reproduces tex B Def 3's
   balanced `(2π)^{n-d}` **exactly** — that is the entire arithmetic of item 24, and it is
   `plancherel_sourceNormalized` / `plancherel_sourceNormalized'` below.
3. ⚠ **The dilation moves the weight too, and for Gevrey it moves the radius.**  Items 22–23's
   `weightedFourierSq W F` evaluates `W` at the **unitary** frequency `ξ`; tex B Def 7's weighted
   square evaluates it at the **source** frequency `η = 2πξ`.  So
   `srcWeightedFourierSq W F = (2π)^n · weightedFourierSq (fun k ξ => W k ((2π) • ξ)) F`
   (`srcWeightedFourierSq_eq`) — the weight is *dilated*, not merely rescaled.  Cluster O1
   (`srcSobolev_comparable`, `srcSobolevSubspace_eq`, `srcGevrey_sandwich`,
   `srcGevreySubspace_sandwich`) turns the consequences into proved, citable statements:
   * **Sobolev:** `sobolevSubspace r` **is** the source's `H^r` *as a set*, with the two squared
     functionals comparable with the explicit constants `(2π)^n` and `(2π)^{n} (2π)^{2r}` — a
     two-sided comparison, **not** an equality up to one factor: for `r > 0` the norm ratio is
     pinned only to `[(2π)^{n/2}, (2π)^{n/2+r}]`.
   * **Gevrey:** `exp(λ⟨k,2πξ⟩^s)` and `exp(λ⟨k,ξ⟩^s)` are **not** comparable.  What is true is a
     two-sided inclusion **with a change of radius**,
     `gevreySubspace σ (λ(2π)^s) s ⊆ (source's G^{s,λ,σ}) ⊆ gevreySubspace σ λ s`.
     A downstream consumer that reads the repo's Gevrey space as the source's *at the same radius*
     is wrong in one direction.  This is the new fidelity finding of the item-24/25 planning pass.

## Two coefficient objects are needed, not one

`Fcyl d n F` is an `Lp` class, so `srcCoeff d n F (k, η)` — defined off the canonical
representative — is only meaningful **a.e. in `η`**.  But tex B Thms 9/10 evaluate the coefficient
at the *single points* `η = 0` and `η + t k`, which are null.  So item 24 emits **both**:

* `srcCoeff` (24.10) — total, `Lp`-based, the object every `∑ₖ∫` identity uses;
* `srcCoeffIntegral` (24.11) — the literal integral `∫ v, e^{-i⟪v,η⟫} f_k(v) dv`, defined
  pointwise everywhere, whose statements carry `Integrable f_k`.

`coeFn_srcCoeff_eq_srcCoeffIntegral` (24.13) is the bridge.  **Getting this backwards makes the
pointwise §10 statements representative-dependent, i.e. false as stated**, so every pointwise
statement in `SourceNormalized/` is against `srcCoeffIntegral`.

## Invariant lift: `2 * Real.pi` lives here

Items 1–23 obey the repo invariant "`2 * Real.pi` occurs only in `Internal/TorusBox.lean`".  That
invariant is **deliberately lifted for `SourceNormalized/` and nowhere else**: this subdirectory is
the designated home of the source's constants.  Items 1–23 still contain zero occurrences of
`Real.pi` outside `Internal/TorusBox.lean`.

## Deviation from the blueprint's literal displays (disclosed, not a weakening)

Items 24.28/24.29 are stated in the equivalent multiplied-out form
`ofReal ((2π)^n) * sobolevFourierSq r F ≤ srcWeightedFourierSq …` rather than the blueprint's
`sobolevFourierSq r F ≤ ofReal (((2π)^n)⁻¹) * srcWeightedFourierSq …`; the two differ by
multiplication by the finite nonzero constant `ofReal ((2π)^n)` and the multiplied form avoids an
`ℝ≥0∞` inverse.  The blueprint's hypothesis `s ≤ 1` on `srcGevrey_sandwich` is **dropped as
unnecessary** (only `0 ≤ s` is used), in the same style as items 18.20/19.5.

## Main declarations

* `boxNormSq` (24.6), `boxNormSq_eq_enorm_sq` (24.7), `boxNorm` (24.8) with `boxNorm_sq`,
  `boxNorm_sq_eq_toReal_boxNormSq` (24.9) — tex B **Def 3**'s `‖f‖_{L²_{x,v}(Q_d×ℝⁿ)}`.
* `srcCoeff` (24.10), `srcCoeffIntegral` (24.11) — tex B **Def 2**.
* `fourier_apply_inv_twoPi_smul`, `quasiMeasurePreserving_inv_twoPi_smul`,
  `lintegral_comp_inv_twoPi_smul` (24.12) — **audit finding A1, discharged.**
* `coeFn_srcCoeff_eq_srcCoeffIntegral` (24.13).
* `lintegral_enorm_sq_srcCoeff_slice` (24.14), `tsum_lintegral_enorm_sq_srcCoeff` (24.15),
  `tsum_integral_norm_sq_srcCoeff` (24.16).
* **`plancherel_sourceNormalized` (24.17)**, `plancherel_sourceNormalized'` (24.18),
  `plancherel_sourceNormalized_of_dim_eq` (24.19) — tex B **Def 3**.
* `srcCoeff_congr_ae`, `srcCoeff_add`, `srcCoeff_smul` (24.20).
* `srcRealizes` (24.21), **`srcRealizes_iff_realizes_dilate` (24.22)**, `srcRealizes_unique`
  (24.23) — tex B **Def 12**.
* `srcWeightedFourierSq` (24.24), `srcWeightedFourierSq_eq` (24.25),
  `mixedBracket_le_mixedBracket_twoPi_smul` / `mixedBracket_twoPi_smul_le` (24.26/24.27),
  `srcSobolev_comparable` / `srcSobolevSubspace_eq` (24.28),
  `srcGevrey_sandwich` / `srcGevreySubspace_sandwich` (24.29) — cluster **O1**.
-/

namespace CylinderFourier

open MeasureTheory Internal.TorusBox
open scoped ENNReal FourierTransform CylinderFourier

variable {d n : ℕ}

/-! ## Items 24.6–24.9 — the source's box `L²` norm  [tex B **Def 3**] -/

/-- **Item 24.6.  The source's squared `L²` norm in box coordinates** (tex B **Def 3**'s
`‖f‖²_{L²_{x,v}(Q_d × ℝⁿ)}`): the `ℝ≥0∞`-valued lower Lebesgue integral of `|f|²` over
`Q_d × ℝⁿ`, against the restricted Lebesgue measure of the box. -/
noncomputable def boxNormSq (d n : ℕ) (F : CylinderL2 d n) : ℝ≥0∞ :=
  ∫⁻ q, ‖(F : Cylinder d n → ℂ) (boxToCylinder d n q)‖ₑ ^ 2 ∂(boxCylinderMeasure d n)

/-- **Item 24.7.  The F0 divergence as a proved scalar identity.**  The source's box `L²` mass is
`(2π)^d` times the repo's mass-1 `L²` mass. -/
theorem boxNormSq_eq_enorm_sq (F : CylinderL2 d n) :
    boxNormSq d n F = ENNReal.ofReal ((2 * Real.pi) ^ d) * ‖F‖ₑ ^ 2 := by
  have hmeas : AEMeasurable (fun p : Cylinder d n => ‖(F : Cylinder d n → ℂ) p‖ₑ ^ 2)
      (cylinderMeasure d n) := ((Lp.aestronglyMeasurable F).enorm).pow_const 2
  rw [boxNormSq, lintegral_boxCylinder hmeas, ← eLpNorm_two_sq _ _ (Lp.aestronglyMeasurable F),
    ← Lp.enorm_def]

/-- **Item 24.8.  The source's box `L²` norm** (tex B **Def 3**'s `‖f‖_{L²_{x,v}(Q_d × ℝⁿ)}`).
Defined as the convenient closed form `√((2π)^d) ‖f‖`; `boxNorm_sq_eq_toReal_boxNormSq` is the
certificate that this *is* item 24.6's integral. -/
noncomputable def boxNorm (d n : ℕ) (F : CylinderL2 d n) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ d) * ‖F‖

theorem boxNorm_nonneg (F : CylinderL2 d n) : 0 ≤ boxNorm d n F := by
  rw [boxNorm]; positivity

/-- The algebraic handle: `‖f‖²_{L²(Q_d×ℝⁿ)} = (2π)^d ‖f‖²_{L²(T^d×ℝⁿ)}`. -/
theorem boxNorm_sq (F : CylinderL2 d n) :
    boxNorm d n F ^ 2 = (2 * Real.pi) ^ d * ‖F‖ ^ 2 := by
  have h : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
  rw [boxNorm, mul_pow, Real.sq_sqrt h]

theorem boxNorm_eq_zero_iff {F : CylinderL2 d n} : boxNorm d n F = 0 ↔ F = 0 := by
  have hpos : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr (by positivity)
  rw [boxNorm, mul_eq_zero]
  simp [hpos.ne', norm_eq_zero]

/-- **Item 24.9.  The certificate.**  The convenient definition `boxNorm` really is the square
root of tex B Def 3's box integral. -/
theorem boxNorm_sq_eq_toReal_boxNormSq (F : CylinderL2 d n) :
    boxNorm d n F ^ 2 = (boxNormSq d n F).toReal := by
  have h : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
  rw [boxNormSq_eq_enorm_sq, ENNReal.toReal_mul, ENNReal.toReal_ofReal h, boxNorm_sq,
    ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg F), ENNReal.toReal_ofReal (by
      positivity)]

/-- Slicing an a.e. statement on the cylinder in the **velocity** variable first (the reference
measure is `torusMeasure ⊗ volume`, so `Measure.ae_ae_of_ae_prod` alone gives the other order).
Shared infrastructure for `SourceNormalized/EtaDeriv.lean` and `SourceNormalized/Shear.lean`. -/
theorem ae_slice_of_ae_cylinderMeasure {P : Cylinder d n → Prop}
    (h : ∀ᵐ p ∂(cylinderMeasure d n), P p) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ᵐ x ∂(torusMeasure d), P (x, v) := by
  rw [cylinderMeasure_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ν := torusMeasure d)
      ).quasiMeasurePreserving.ae h)

/-! ## Items 24.10–24.11 — the two source-normalized coefficient objects  [tex B **Def 2**] -/

/-- **Item 24.10.  The source-normalized mixed coefficient** (tex B **Def 2**'s `f̂(k, η)`):
the repo's unitary coefficient evaluated at the *dilated* frequency,

`f̂(k, η) := (Fcyl d n F) (k, (2π)⁻¹ • η)`.

This is the defining equation of the dilation ledger (module docstring).  It is `Lp`-based, hence
meaningful only a.e. in `η`; the pointwise companion is `srcCoeffIntegral`. -/
noncomputable def srcCoeff (d n : ℕ) (F : CylinderL2 d n) : CoeffIndex d n → ℂ :=
  fun p => (Fcyl d n F : CoeffIndex d n → ℂ) (p.1, (2 * Real.pi)⁻¹ • p.2)

@[simp]
theorem srcCoeff_apply (F : CylinderL2 d n) (p : CoeffIndex d n) :
    srcCoeff d n F p = (Fcyl d n F : CoeffIndex d n → ℂ) (p.1, (2 * Real.pi)⁻¹ • p.2) := rfl

/-- **Item 24.11.  The source-normalized coefficient as a literal integral** (tex B **Def 2**'s
second display, verbatim):

`f̂(k, η) = ∫_{ℝⁿ} e^{-i⟪v,η⟫} f_k(v) dv`,  where  `f_k(v) = (2π)^{-d} ∫_{Q_d} f(x,v) e^{-ik·x} dx`

(the inner `(2π)^{-d}` is item 4's `mFourierCoeff_eq_boxFourierCoeff`).  **Total**: a Bochner
integral of a non-integrable function is `0`, so no hypothesis appears in the definition; the
`Integrable f_k` hypothesis enters only in `coeFn_srcCoeff_eq_srcCoeffIntegral`.

**This is the object every pointwise statement of `SourceNormalized/` uses**, because `η = 0` and
`η + t k` are null sets for the `Lp`-based `srcCoeff`. -/
noncomputable def srcCoeffIntegral (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin n), Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
    * UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k

theorem srcCoeffIntegral_apply (F : CylinderL2 d n) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    srcCoeffIntegral d n F k η
      = ∫ v : EuclideanSpace ℝ (Fin n), Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k := rfl

/-! ## Item 24.12 — audit finding A1, discharged

The three lemmas of this section are the whole content of the phase/dilation reconciliation: the
first says the source's kernel *is* Mathlib's at the dilated frequency (no constant), the second
and third say that under an `η`-integral the dilation costs exactly `(2π)^n`. -/

/-- **Item 24.12, pointwise.**  Mathlib's `𝓕`, evaluated at the dilated frequency `(2π)⁻¹ η`, is
the source `.tex`'s unnormalized velocity transform at `η`:

`𝓕 g ((2π)⁻¹ • η) = ∫ v, e^{-i⟪v,η⟫} g v`.

**No constant.**  This is audit finding A1 in its cheapest form: at a *fixed* frequency the two
conventions differ by nothing at all, only by where the frequency is read off. -/
theorem fourier_apply_inv_twoPi_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (g : V → ℂ) (η : V) :
    𝓕 g ((2 * Real.pi)⁻¹ • η)
      = ∫ v, Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ))) * g v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [real_inner_smul_right, smul_eq_mul]
  congr 2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The frequency dilation is quasi-measure-preserving for Lebesgue measure, which is what lets
a.e. statements be transported along it. -/
theorem quasiMeasurePreserving_inv_twoPi_smul (n : ℕ) :
    QuasiMeasurePreserving
      (fun η : EuclideanSpace ℝ (Fin n) => (2 * Real.pi)⁻¹ • η) volume volume := by
  have hr : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
    simp only [ne_eq, inv_eq_zero]
    positivity
  refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hr]
  exact Measure.smul_absolutelyContinuous

/-- **Item 24.12, the Jacobian.**  Under an `η`-integral the frequency dilation costs exactly
`(2π)^n`:

`∫⁻ η, g ((2π)⁻¹ • η) dη = (2π)^n ∫⁻ ξ, g ξ dξ`.

Stated with `∫⁻`, so no integrability side condition is needed.  Mathlib has only the Bochner
`Measure.integral_comp_smul`, so this `ℝ≥0∞` form is new (the gap noted in the blueprint's reuse
audit). -/
theorem lintegral_comp_inv_twoPi_smul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : AEMeasurable g (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫⁻ η : EuclideanSpace ℝ (Fin n), g ((2 * Real.pi)⁻¹ • η)
      = ENNReal.ofReal ((2 * Real.pi) ^ n) * ∫⁻ ξ : EuclideanSpace ℝ (Fin n), g ξ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
    simp only [ne_eq, inv_eq_zero]; positivity
  have hmap : Measure.map (fun η : EuclideanSpace ℝ (Fin n) => (2 * Real.pi)⁻¹ • η) volume
      = ENNReal.ofReal ((2 * Real.pi) ^ n) • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hr,
      finrank_euclideanSpace_fin]
    congr 1
    rw [← inv_pow, inv_inv, abs_of_pos (by positivity)]
  have hg' : AEMeasurable g
      (Measure.map (fun η : EuclideanSpace ℝ (Fin n) => (2 * Real.pi)⁻¹ • η) volume) := by
    rw [hmap]
    exact hg.mono' Measure.smul_absolutelyContinuous
  rw [← lintegral_map' hg' (measurable_const_smul _).aemeasurable, hmap, lintegral_smul_measure,
    smul_eq_mul]

/-- **Item 24.13.  The two coefficient objects agree a.e.**  For every lattice frequency `k` and
almost every source frequency `η`, the `Lp`-based `srcCoeff` equals the literal integral
`srcCoeffIntegral`.

**Disclosed weakening (n):** the hypothesis `Integrable f_k` is added — the source's inner integral
`∫ f_k(v) e^{-i v·η} dv` converges absolutely only for `f_k ∈ L¹`, which tex B Def 2 leaves
implicit.  **Disclosed weakening (a):** the conclusion is a.e. in `η`, not everywhere, which is
intrinsic to `Lp` classes. -/
theorem coeFn_srcCoeff_eq_srcCoeffIntegral (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ)
    (hint : Integrable
      (fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k)
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fun η => srcCoeff d n F (k, η)) =ᵐ[volume] fun η => srcCoeffIntegral d n F k η := by
  have h := coeFn_Fcyl_slice_eq_fourierIntegral d n F k hint
  have h' := (quasiMeasurePreserving_inv_twoPi_smul n).ae_eq_comp h
  refine h'.trans (Filter.Eventually.of_forall fun η => ?_)
  exact fourier_apply_inv_twoPi_smul _ η

/-! ## Items 24.14–24.19 — the balanced Plancherel identity  [tex B **Def 3**] -/

/-- **Item 24.14.  The velocity leg of the reconciliation, per lattice mode.** -/
theorem lintegral_enorm_sq_srcCoeff_slice (F : CylinderL2 d n) (k : Fin d → ℤ) :
    ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ₑ ^ 2
      = ENNReal.ofReal ((2 * Real.pi) ^ n)
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ ^ 2 := by
  exact lintegral_comp_inv_twoPi_smul
    ((aestronglyMeasurable_coeffSlice (Fcyl d n F) k).enorm.pow_const 2)

/-- **Item 24.15.**  Summing item 24.14 over the lattice: the source-normalized coefficient
functional is `(2π)^n` times the repo's, with the constant explicit. -/
theorem tsum_lintegral_enorm_sq_srcCoeff (F : CylinderL2 d n) :
    (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ₑ ^ 2)
      = ENNReal.ofReal ((2 * Real.pi) ^ n) * ‖F‖ₑ ^ 2 := by
  have hmeas : AEMeasurable
      (fun p : CoeffIndex d n => ‖(Fcyl d n F : CoeffIndex d n → ℂ) p‖ₑ ^ 2)
      (coeffMeasure d n) := ((Lp.aestronglyMeasurable (Fcyl d n F)).enorm).pow_const 2
  have hen : ‖Fcyl d n F‖ₑ = ‖F‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_Fcyl]
  calc (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ₑ ^ 2)
      = ∑' k : Fin d → ℤ, ENNReal.ofReal ((2 * Real.pi) ^ n)
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
              ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ ^ 2 :=
        tsum_congr fun k => lintegral_enorm_sq_srcCoeff_slice F k
    _ = ENNReal.ofReal ((2 * Real.pi) ^ n) * ∑' k : Fin d → ℤ,
          ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ ^ 2 :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 * Real.pi) ^ n) * ‖F‖ₑ ^ 2 := by
        rw [← lintegral_coeffMeasure_eq_tsum_lintegral hmeas,
          ← eLpNorm_two_sq _ _ (Lp.aestronglyMeasurable (Fcyl d n F)),
          ← Lp.enorm_def, hen]

/-- Each `η`-slice of the source coefficient functional is the dilated repo slice, in the real
Bochner display.  No integrability hypothesis: `Measure.integral_comp_smul` is unconditional. -/
theorem integral_norm_sq_srcCoeff_slice (F : CylinderL2 d n) (k : Fin d → ℤ) :
    ∫ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ ^ 2
      = (2 * Real.pi) ^ n
          * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun ξ : EuclideanSpace ℝ (Fin n) => ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ ^ 2)
    ((2 * Real.pi)⁻¹)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← inv_pow, inv_inv,
    abs_of_pos (by positivity : (0:ℝ) < (2 * Real.pi) ^ n)] at h
  exact h

/-- **Item 24.16.  The real Bochner display of the reconciliation.**

`∑ₖ ∫ |f̂(k, η)|² dη = (2π)^n ‖f‖²_{L²(T^d×ℝⁿ)}`. -/
theorem tsum_integral_norm_sq_srcCoeff (F : CylinderL2 d n) :
    (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ ^ 2)
      = (2 * Real.pi) ^ n * ‖F‖ ^ 2 := by
  calc (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ ^ 2)
      = ∑' k : Fin d → ℤ, (2 * Real.pi) ^ n
          * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ ^ 2 :=
        tsum_congr fun k => integral_norm_sq_srcCoeff_slice F k
    _ = (2 * Real.pi) ^ n * ∑' k : Fin d → ℤ,
          ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ ^ 2 :=
        tsum_mul_left
    _ = (2 * Real.pi) ^ n * ‖F‖ ^ 2 := by rw [← plancherel d n F]

/-- **Item 24.17.  THE BALANCED MIXED PLANCHEREL IDENTITY** (tex B **Def 3**, first display), in
tex B's own letters:

`(2π)^n ‖f‖²_{L²_{x,v}(Q_d × ℝⁿ)} = (2π)^d ∑ₖ ∫_{ℝⁿ} |f̂(k, η)|² dη`.

This is blueprint item 24 delivered.  The `(2π)^n` comes from the velocity frequency dilation
(item 24.12), the `(2π)^d` from the position box bridge (item 24.1); nothing else contributes. -/
theorem plancherel_sourceNormalized (d n : ℕ) (F : CylinderL2 d n) :
    (2 * Real.pi) ^ n * boxNorm d n F ^ 2
      = (2 * Real.pi) ^ d
          * ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ ^ 2 := by
  rw [boxNorm_sq, tsum_integral_norm_sq_srcCoeff]
  ring

/-- **Item 24.18.  Tex B Def 3's second display**, the `(2π)^{n-d}` form:

`∑ₖ ∫ |f̂(k, η)|² dη = (2π)^{n-d} ‖f‖²_{L²_{x,v}(Q_d × ℝⁿ)}`.

⚠ The exponent is a **`zpow`** with an `ℤ` exponent `(n - d : ℤ)`: it is genuinely negative for
`n < d`, and a `Nat` subtraction would silently truncate to `0` and make the statement false off
the diagonal (tripwire: instantiate at `(d, n) = (5, 1)`). -/
theorem plancherel_sourceNormalized' (d n : ℕ) (F : CylinderL2 d n) :
    (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n), ‖srcCoeff d n F (k, η)‖ ^ 2)
      = (2 * Real.pi) ^ (n - d : ℤ) * boxNorm d n F ^ 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [tsum_integral_norm_sq_srcCoeff, boxNorm_sq, zpow_sub₀ hpi, zpow_natCast, zpow_natCast]
  field_simp

/-- **Item 24.19.  Tex B Def 3's final sentence**: in the equal-dimensional case `n = d` the
combined constant is `1`. -/
theorem plancherel_sourceNormalized_of_dim_eq (d : ℕ) (F : CylinderL2 d d) :
    (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d), ‖srcCoeff d d F (k, η)‖ ^ 2)
      = boxNorm d d F ^ 2 := by
  rw [plancherel_sourceNormalized' d d F, sub_self, zpow_zero, one_mul]

/-! ## Item 24.20 — linearity of the source coefficient -/

/-- A velocity-frequency dilation of the *coefficient index space* is quasi-measure-preserving for
`coeffMeasure d n = count ⊗ volume`: the lattice leg is untouched, the velocity-frequency leg
picks up the Haar Jacobian, which is a finite nonzero scalar and hence absolutely continuous. -/
theorem quasiMeasurePreserving_coeffDilate (d n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving
      (fun p : CoeffIndex d n => (p.1, r • p.2)) (coeffMeasure d n) (coeffMeasure d n) := by
  have hfun : (fun p : CoeffIndex d n => (p.1, r • p.2))
      = Prod.map (id : (Fin d → ℤ) → (Fin d → ℤ))
          (fun η : EuclideanSpace ℝ (Fin n) => r • η) := rfl
  refine ⟨(measurable_fst.prodMk ((measurable_const_smul r).comp measurable_snd)).aemeasurable, ?_⟩
  have hmap : Measure.map (fun p : CoeffIndex d n => (p.1, r • p.2)) (coeffMeasure d n)
      = ENNReal.ofReal |(r ^ n)⁻¹| • coeffMeasure d n := by
    rw [hfun, coeffMeasure_eq_prod, ← Measure.map_prod_map
      (f := (id : (Fin d → ℤ) → (Fin d → ℤ)))
      (g := fun η : EuclideanSpace ℝ (Fin n) => r • η) _ _ measurable_id
      (measurable_const_smul r), Measure.map_id,
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hr,
      finrank_euclideanSpace_fin, Measure.prod_smul_right]
  rw [hmap]
  exact Measure.smul_absolutelyContinuous

/-- The frequency dilation `η ↦ (2π)⁻¹ η` on the coefficient index space is
quasi-measure-preserving — the direction that turns `Realizes` into `srcRealizes`. -/
theorem quasiMeasurePreserving_srcDilate (d n : ℕ) :
    QuasiMeasurePreserving
      (fun p : CoeffIndex d n => (p.1, (2 * Real.pi)⁻¹ • p.2))
      (coeffMeasure d n) (coeffMeasure d n) :=
  quasiMeasurePreserving_coeffDilate d n (by simp only [ne_eq, inv_eq_zero]; positivity)

/-- The inverse frequency dilation on the coefficient index space is quasi-measure-preserving
too — this is the direction that turns `srcRealizes` back into `Realizes`. -/
theorem quasiMeasurePreserving_srcDilate_symm (d n : ℕ) :
    QuasiMeasurePreserving
      (fun p : CoeffIndex d n => (p.1, (2 * Real.pi) • p.2))
      (coeffMeasure d n) (coeffMeasure d n) :=
  quasiMeasurePreserving_coeffDilate d n (by positivity)

/-- **Item 24.20.**  The source coefficient only sees the a.e.-class of the repo coefficient
field, transported along the dilation. -/
theorem srcCoeff_congr_ae {F : CylinderL2 d n} {a : CoeffIndex d n → ℂ}
    (h : (Fcyl d n F : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n] a) :
    srcCoeff d n F =ᵐ[coeffMeasure d n] fun p => a (p.1, (2 * Real.pi)⁻¹ • p.2) :=
  (quasiMeasurePreserving_srcDilate d n).ae_eq_comp h

/-- **Item 24.20.**  Additivity of the source coefficient (a.e., as `Lp` forces). -/
theorem srcCoeff_add (F G : CylinderL2 d n) :
    srcCoeff d n (F + G) =ᵐ[coeffMeasure d n] srcCoeff d n F + srcCoeff d n G := by
  have h : (Fcyl d n (F + G) : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n]
      (Fcyl d n F : CoeffIndex d n → ℂ) + (Fcyl d n G : CoeffIndex d n → ℂ) := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  exact srcCoeff_congr_ae h

/-- **Item 24.20.**  Homogeneity of the source coefficient (a.e.). -/
theorem srcCoeff_smul (c : ℂ) (F : CylinderL2 d n) :
    srcCoeff d n (c • F) =ᵐ[coeffMeasure d n] c • srcCoeff d n F := by
  have h : (Fcyl d n (c • F) : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n]
      c • (Fcyl d n F : CoeffIndex d n → ℂ) := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  exact srcCoeff_congr_ae h

/-! ## Items 24.21–24.23 — the source-normalized realization convention  [tex B **Def 12**] -/

/-- **Item 24.21.  Source-normalized realization** (tex B **Def 12**): `g` realizes the mixed
multiplier `A` applied to `f` in the *source's* frequency variable,

`ĝ(k, η) = A(k, η) f̂(k, η)`  (`coeffMeasure`-a.e.),

where both coefficients are the source-normalized ones.  ⚠ This is **not** item 21's
`Realizes A f g`: see `srcRealizes_iff_realizes_dilate`. -/
def srcRealizes (d n : ℕ) (A : MixedSymbol d n) (F G : CylinderL2 d n) : Prop :=
  srcCoeff d n G =ᵐ[coeffMeasure d n] fun p => A p * srcCoeff d n F p

/-- **Item 24.22.  THE DISCLOSURE LEMMA OF THE SLICE.**  Tex B Def 12, read in the source's
frequency variable, is item 21's `Realizes` **of the dilated symbol**:

`srcRealizes A f g ↔ Realizes (fun (k, ξ) => A (k, (2π) • ξ)) f g`.

This is what stops a downstream user from reading item 21's `Realizes A f g` as tex B Def 12 at
the *same* symbol `A`.  No new realization predicate is introduced anywhere; this equivalence is
the only thing item 24 adds around tex B Def 12. -/
theorem srcRealizes_iff_realizes_dilate (A : MixedSymbol d n) (F G : CylinderL2 d n) :
    srcRealizes d n A F G ↔ Realizes (fun p => A (p.1, (2 * Real.pi) • p.2)) F G := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcancel : ∀ x : EuclideanSpace ℝ (Fin n), (2 * Real.pi)⁻¹ • (2 * Real.pi) • x = x := by
    intro x
    rw [smul_smul, inv_mul_cancel₀ hpi, one_smul]
  have hcancel' : ∀ x : EuclideanSpace ℝ (Fin n), (2 * Real.pi) • (2 * Real.pi)⁻¹ • x = x := by
    intro x
    rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
  constructor
  · intro h
    have h' := (quasiMeasurePreserving_srcDilate_symm d n).ae_eq_comp h
    rw [realizes_iff]
    filter_upwards [h'] with p hp
    simp only [Function.comp_apply, srcCoeff_apply, hcancel] at hp
    rw [hp, formalCoeff_apply]
  · intro h
    rw [realizes_iff] at h
    have h' := (quasiMeasurePreserving_srcDilate d n).ae_eq_comp h
    filter_upwards [h'] with p hp
    simp only [Function.comp_apply, formalCoeff_apply, hcancel'] at hp
    simpa only [srcCoeff_apply] using hp

/-- **Item 24.23.  Uniqueness of source-normalized realizations** (tex B Def 12's implicit
uniqueness clause), transported from item 21.10. -/
theorem srcRealizes_unique {A : MixedSymbol d n} {F G₁ G₂ : CylinderL2 d n}
    (h₁ : srcRealizes d n A F G₁) (h₂ : srcRealizes d n A F G₂) : G₁ = G₂ :=
  realize_unique ((srcRealizes_iff_realizes_dilate A F G₁).mp h₁)
    ((srcRealizes_iff_realizes_dilate A F G₂).mp h₂)

/-! ## Items 24.24–24.29 — cluster O1: the weight-dilation ledger

⚠ The new fidelity finding of the item-24/25 planning pass, made proved and citable rather than
prose.  See the module docstring, consequence 3. -/

/-- **Item 24.24.  The source-normalized weighted coefficient square** (tex B **Def 7**, read in
the source's frequency variable):

`𝓜(Wf̂) := ∑ₖ ∫ W(k, η)² |f̂(k, η)|² dη`,   with `η` the **source** frequency. -/
noncomputable def srcWeightedFourierSq (W : MixedWeight d n) (F : CylinderL2 d n) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
    ENNReal.ofReal (W k η) ^ 2 * ‖srcCoeff d n F (k, η)‖ₑ ^ 2

/-- **Item 24.25.  THE WEIGHT-DILATION FINDING.**  The source-normalized weighted square is
`(2π)^n` times the repo's weighted square **at the dilated weight**:

`srcWeightedFourierSq W f = (2π)^n · weightedFourierSq (fun k ξ => W k ((2π) • ξ)) f`.

The weight is *dilated*, not merely rescaled — which is why the Gevrey radius moves (item
24.29) while the Sobolev exponent does not (item 24.28). -/
theorem srcWeightedFourierSq_eq {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (F : CylinderL2 d n) :
    srcWeightedFourierSq W F
      = ENNReal.ofReal ((2 * Real.pi) ^ n)
          * weightedFourierSq (fun k ξ => W k ((2 * Real.pi) • ξ)) F := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcancel : ∀ x : EuclideanSpace ℝ (Fin n), (2 * Real.pi) • (2 * Real.pi)⁻¹ • x = x := by
    intro x
    rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
  rw [srcWeightedFourierSq, weightedFourierSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  set g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal (W k ((2 * Real.pi) • ξ)) ^ 2
      * ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ ^ 2 with hgdef
  have hgmeas : AEMeasurable g (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hgdef]
    exact ((((hW k).comp (measurable_const_smul _)).ennreal_ofReal).pow_const
      2).aemeasurable.mul ((aestronglyMeasurable_coeffSlice (Fcyl d n F) k).enorm.pow_const 2)
  have hpt : ∀ η : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (W k η) ^ 2 * ‖srcCoeff d n F (k, η)‖ₑ ^ 2 = g ((2 * Real.pi)⁻¹ • η) := by
    intro η
    rw [hgdef]
    simp only [srcCoeff_apply, hcancel]
  calc ∫⁻ η : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (W k η) ^ 2 * ‖srcCoeff d n F (k, η)‖ₑ ^ 2
      = ∫⁻ η : EuclideanSpace ℝ (Fin n), g ((2 * Real.pi)⁻¹ • η) := by
        exact lintegral_congr fun η => hpt η
    _ = ENNReal.ofReal ((2 * Real.pi) ^ n) * ∫⁻ ξ : EuclideanSpace ℝ (Fin n), g ξ :=
        lintegral_comp_inv_twoPi_smul hgmeas

/-- **Item 24.26.**  The mixed bracket grows under the frequency dilation: `⟨k, ξ⟩ ≤ ⟨k, 2πξ⟩`,
because `1 ≤ 2π`. -/
theorem mixedBracket_le_mixedBracket_twoPi_smul (k : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k ξ ≤ mixedBracket k ((2 * Real.pi) • ξ) := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hnorm : ‖(2 * Real.pi) • ξ‖ = (2 * Real.pi) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hmono : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
  have hsq : ‖ξ‖ ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg ξ) hmono]
  rw [mixedBracket, mixedBracket, hnorm]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Item 24.27.**  The matching upper bound: `⟨k, 2πξ⟩ ≤ 2π ⟨k, ξ⟩`.  Together with item 24.26
this is the two-sided comparison the whole ledger rests on. -/
theorem mixedBracket_twoPi_smul_le (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k ((2 * Real.pi) • ξ) ≤ (2 * Real.pi) * mixedBracket k ξ := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : ‖(2 * Real.pi) • ξ‖ = (2 * Real.pi) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  have hsq : (2 * Real.pi) * mixedBracket k ξ
      = Real.sqrt ((2 * Real.pi) ^ 2 * (1 + latticeNorm k ^ 2 + ‖ξ‖ ^ 2)) := by
    rw [mixedBracket, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have h4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [h2pi]
  rw [mixedBracket, hnorm, hsq]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [h4, sq_nonneg (latticeNorm k), sq_nonneg ‖ξ‖]

/-- **Item 24.28.  The Sobolev half of the ledger.**  For `0 ≤ r` the source's weighted square at
the Sobolev weight and the repo's `sobolevFourierSq r` are comparable with the **explicit**
constants `(2π)^n` and `(2π)^n (2π)^{2r}`:

`(2π)^n S_{H^r}(f) ≤ srcWeightedFourierSq w_r f ≤ (2π)^n ((2π)^r)² S_{H^r}(f)`.

So the source's `H^r` and the repo's `sobolevSubspace r` are the **same set**
(`srcSobolevSubspace_eq`).

**No single factor relates the two norms** (audit finding A1).  Because the dilation moves the
*weight* rather than rescaling it (`srcWeightedFourierSq_eq`), what is proved is **two-sided
comparability**, not an equality up to a constant: for `r > 0` the ratio
`‖f‖_{src,H^r} / ‖f‖_{H^r}` is only pinned to the interval `[(2π)^{n/2}, (2π)^{n/2+r}]`, and both
endpoints are attained in the limit (concentrating `f` near `ξ = 0` gives the lower one, pushing it
to `‖ξ‖ → ∞` the upper one).  Only at `r = 0` do the two bounds coincide, at the Plancherel factor
`(2π)^{n/2}`. -/
theorem srcSobolev_comparable {r : ℝ} (hr : 0 ≤ r) (F : CylinderL2 d n) :
    ENNReal.ofReal ((2 * Real.pi) ^ n) * sobolevFourierSq r F
        ≤ srcWeightedFourierSq (sobolevWeight r) F
      ∧ srcWeightedFourierSq (sobolevWeight r) F
        ≤ ENNReal.ofReal ((2 * Real.pi) ^ n * ((2 * Real.pi) ^ r) ^ 2)
            * sobolevFourierSq r F := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrp : (0 : ℝ) ≤ (2 * Real.pi) ^ r := Real.rpow_nonneg hpi.le r
  have heq := srcWeightedFourierSq_eq (measurable_sobolevWeight (n := n) r) F
  constructor
  · rw [heq, sobolevFourierSq]
    gcongr
    refine weightedFourierSq_mono_weight (fun k ξ => ?_) F
    simp only [sobolevWeight_apply]
    exact Real.rpow_le_rpow (mixedBracket_pos k ξ).le
      (mixedBracket_le_mixedBracket_twoPi_smul k ξ) hr
  · rw [heq, sobolevFourierSq,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (2 * Real.pi) ^ n), mul_assoc]
    gcongr
    have hbound : ∀ (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin n)),
        (fun k ξ => sobolevWeight (n := n) r k ((2 * Real.pi) • ξ)) k ξ
          ≤ (2 * Real.pi) ^ r * sobolevWeight r k ξ := by
      intro k ξ
      simp only [sobolevWeight_apply]
      calc mixedBracket k ((2 * Real.pi) • ξ) ^ r
          ≤ ((2 * Real.pi) * mixedBracket k ξ) ^ r :=
            Real.rpow_le_rpow (mixedBracket_pos k _).le (mixedBracket_twoPi_smul_le k ξ) hr
        _ = (2 * Real.pi) ^ r * mixedBracket k ξ ^ r :=
            Real.mul_rpow hpi.le (mixedBracket_pos k ξ).le
    calc weightedFourierSq (fun k ξ => sobolevWeight (n := n) r k ((2 * Real.pi) • ξ)) F
        ≤ ENNReal.ofReal ((2 * Real.pi) ^ r) ^ 2
            * weightedFourierSq (sobolevWeight r) F :=
          weightedFourierSq_le_of_le_mul hrp hbound F
      _ = ENNReal.ofReal (((2 * Real.pi) ^ r) ^ 2) * weightedFourierSq (sobolevWeight r) F := by
          rw [← ENNReal.ofReal_pow hrp]

/-- **Item 24.28, set form.**  The source's `H^r` **is** the repo's `sobolevSubspace r`, as a set,
for every `0 ≤ r`.  Only the norms differ (item 24.28). -/
theorem srcSobolevSubspace_eq {r : ℝ} (hr : 0 ≤ r) :
    {F : CylinderL2 d n | srcWeightedFourierSq (sobolevWeight r) F ≠ ⊤}
      = ((sobolevSubspace (d := d) (n := n) r : Submodule ℂ (CylinderL2 d n)) :
          Set (CylinderL2 d n)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  ext F
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, mem_sobolevSubspace_iff]
  obtain ⟨hlow, hhigh⟩ := srcSobolev_comparable (n := n) hr F
  constructor
  · intro hsrc
    refine fun htop => ?_
    rw [htop] at hlow
    rw [ENNReal.mul_top
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)] at hlow
    exact hsrc (top_le_iff.mp hlow)
  · intro hsob
    refine ne_top_of_le_ne_top ?_ hhigh
    exact ENNReal.mul_ne_top (by finiteness) hsob

/-- **Item 24.29.  THE GEVREY HALF OF THE LEDGER — the sharp form of the finding.**  For
`0 ≤ σ`, `0 ≤ lam`, `0 ≤ s`,

`(2π)^n S_{G^{s,λ,σ}}(f) ≤ srcWeightedFourierSq W_{σ,λ,s} f`  and
`srcWeightedFourierSq W_{σ,λ,s} f ≤ (2π)^n ((2π)^σ)² S_{G^{s,λ(2π)^s,σ}}(f)`.

The two Gevrey functionals on the two sides have **different radii**: `lam` on the left and
`lam · (2π)^s` on the right.  Equality of Gevrey spaces at the *same* radius is **FALSE** — that
is the content of `srcGevreySubspace_sandwich`.

The blueprint's hypothesis `s ≤ 1` is dropped as unnecessary. -/
theorem srcGevrey_sandwich {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (F : CylinderL2 d n) :
    ENNReal.ofReal ((2 * Real.pi) ^ n) * gevreyFourierSq σ lam s F
        ≤ srcWeightedFourierSq (sobolevGevreyWeight σ lam s) F
      ∧ srcWeightedFourierSq (sobolevGevreyWeight σ lam s) F
        ≤ ENNReal.ofReal ((2 * Real.pi) ^ n * ((2 * Real.pi) ^ σ) ^ 2)
            * gevreyFourierSq σ (lam * (2 * Real.pi) ^ s) s F := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsp : (0 : ℝ) ≤ (2 * Real.pi) ^ σ := Real.rpow_nonneg hpi.le σ
  have heq := srcWeightedFourierSq_eq (measurable_sobolevGevreyWeight (n := n) σ lam s) F
  constructor
  · rw [heq, gevreyFourierSq]
    gcongr
    refine weightedFourierSq_mono_weight (fun k ξ => ?_) F
    have hbr := mixedBracket_le_mixedBracket_twoPi_smul (n := n) k ξ
    have h1 : mixedBracket k ξ ^ σ ≤ mixedBracket k ((2 * Real.pi) • ξ) ^ σ :=
      Real.rpow_le_rpow (mixedBracket_pos k ξ).le hbr hσ
    have h2 : mixedBracket k ξ ^ s ≤ mixedBracket k ((2 * Real.pi) • ξ) ^ s :=
      Real.rpow_le_rpow (mixedBracket_pos k ξ).le hbr hs
    simp only [sobolevGevreyWeight]
    refine mul_le_mul h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hlam))
      (Real.exp_nonneg _) (Real.rpow_nonneg (mixedBracket_pos k _).le σ)
  · rw [heq, gevreyFourierSq,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (2 * Real.pi) ^ n), mul_assoc]
    gcongr
    have hbound : ∀ (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin n)),
        (fun k ξ => sobolevGevreyWeight (n := n) σ lam s k ((2 * Real.pi) • ξ)) k ξ
          ≤ (2 * Real.pi) ^ σ * sobolevGevreyWeight σ (lam * (2 * Real.pi) ^ s) s k ξ := by
      intro k ξ
      have hbr := mixedBracket_twoPi_smul_le (n := n) k ξ
      have h1 : mixedBracket k ((2 * Real.pi) • ξ) ^ σ
          ≤ (2 * Real.pi) ^ σ * mixedBracket k ξ ^ σ := by
        calc mixedBracket k ((2 * Real.pi) • ξ) ^ σ
            ≤ ((2 * Real.pi) * mixedBracket k ξ) ^ σ :=
              Real.rpow_le_rpow (mixedBracket_pos k _).le hbr hσ
          _ = (2 * Real.pi) ^ σ * mixedBracket k ξ ^ σ :=
              Real.mul_rpow hpi.le (mixedBracket_pos k ξ).le
      have h2 : mixedBracket k ((2 * Real.pi) • ξ) ^ s
          ≤ (2 * Real.pi) ^ s * mixedBracket k ξ ^ s := by
        calc mixedBracket k ((2 * Real.pi) • ξ) ^ s
            ≤ ((2 * Real.pi) * mixedBracket k ξ) ^ s :=
              Real.rpow_le_rpow (mixedBracket_pos k _).le hbr hs
          _ = (2 * Real.pi) ^ s * mixedBracket k ξ ^ s :=
              Real.mul_rpow hpi.le (mixedBracket_pos k ξ).le
      simp only [sobolevGevreyWeight]
      have hexp : Real.exp (lam * mixedBracket k ((2 * Real.pi) • ξ) ^ s)
          ≤ Real.exp (lam * (2 * Real.pi) ^ s * mixedBracket k ξ ^ s) := by
        refine Real.exp_le_exp.mpr ?_
        calc lam * mixedBracket k ((2 * Real.pi) • ξ) ^ s
            ≤ lam * ((2 * Real.pi) ^ s * mixedBracket k ξ ^ s) := by
              exact mul_le_mul_of_nonneg_left h2 hlam
          _ = lam * (2 * Real.pi) ^ s * mixedBracket k ξ ^ s := by ring
      calc mixedBracket k ((2 * Real.pi) • ξ) ^ σ
            * Real.exp (lam * mixedBracket k ((2 * Real.pi) • ξ) ^ s)
          ≤ ((2 * Real.pi) ^ σ * mixedBracket k ξ ^ σ)
              * Real.exp (lam * (2 * Real.pi) ^ s * mixedBracket k ξ ^ s) :=
            mul_le_mul h1 hexp (Real.exp_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hpi.le σ)
                (Real.rpow_nonneg (mixedBracket_pos k ξ).le σ))
        _ = (2 * Real.pi) ^ σ
              * (mixedBracket k ξ ^ σ
                  * Real.exp (lam * (2 * Real.pi) ^ s * mixedBracket k ξ ^ s)) := by ring
    calc weightedFourierSq
            (fun k ξ => sobolevGevreyWeight (n := n) σ lam s k ((2 * Real.pi) • ξ)) F
        ≤ ENNReal.ofReal ((2 * Real.pi) ^ σ) ^ 2
            * weightedFourierSq (sobolevGevreyWeight σ (lam * (2 * Real.pi) ^ s) s) F :=
          weightedFourierSq_le_of_le_mul hsp hbound F
      _ = ENNReal.ofReal (((2 * Real.pi) ^ σ) ^ 2)
            * weightedFourierSq (sobolevGevreyWeight σ (lam * (2 * Real.pi) ^ s) s) F := by
          rw [← ENNReal.ofReal_pow hsp]

/-- **Item 24.29, set form — THE FINDING, stated as a two-sided inclusion with a radius change.**

`gevreySubspace σ (lam·(2π)^s) s ⊆ (the source's G^{s,λ,σ}) ⊆ gevreySubspace σ lam s`.

Both inclusions can be strict: the repo's Gevrey space equals the source's **only after** the
radius change `lam ↦ lam·(2π)^s`.  A downstream Landau argument that reads the repo's Gevrey
radius as the source's is off by `(2π)^s` in one direction. -/
theorem srcGevreySubspace_sandwich {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    ((gevreySubspace (d := d) (n := n) σ (lam * (2 * Real.pi) ^ s) s :
          Submodule ℂ (CylinderL2 d n)) : Set (CylinderL2 d n))
        ⊆ {F | srcWeightedFourierSq (sobolevGevreyWeight σ lam s) F ≠ ⊤}
      ∧ {F : CylinderL2 d n | srcWeightedFourierSq (sobolevGevreyWeight σ lam s) F ≠ ⊤}
        ⊆ ((gevreySubspace (d := d) (n := n) σ lam s : Submodule ℂ (CylinderL2 d n)) :
            Set (CylinderL2 d n)) := by
  constructor
  · intro F hF
    simp only [SetLike.mem_coe, mem_gevreySubspace_iff] at hF
    obtain ⟨-, hhigh⟩ := srcGevrey_sandwich (n := n) hσ hlam hs F
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hF) hhigh
  · intro F hF
    simp only [Set.mem_setOf_eq] at hF
    simp only [SetLike.mem_coe, mem_gevreySubspace_iff]
    obtain ⟨hlow, -⟩ := srcGevrey_sandwich (n := n) hσ hlam hs F
    refine fun htop => ?_
    rw [htop, ENNReal.mul_top
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)] at hlow
    exact hF (top_le_iff.mp hlow)

end CylinderFourier
