import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice

/-!
# The mixed coefficient as the source `.tex`'s concrete iterated integral

Blueprint item 14C.  Item 14B (`Slice`) characterized `positionCoeff` only *abstractly*: as the
adjoint of the elementary-tensor injection, pinned down by `positionCoeff_tprodL2` plus item 6's
uniqueness.  This module identifies it with the integral the source `.tex` actually writes:

`coeFn_positionCoeff : (positionCoeff d n k F) v = mFourierCoeff (F (·, v)) k`  (a.e. `v`)

which, after `Internal.TorusBox`'s `mFourierCoeff_eq_boxFourierCoeff` (blueprint item 4), is
verbatim the tex's `f_k(v) = (2π)^{-d} ∫_{Q_d} F(x, v) e^{-ik·x} dx` — **with no residual
constant**.  Chaining it with item 14.23 gives the full iterated-integral description of
`Fcyl`'s coefficient, `coeFn_Fcyl_slice_eq_fourierIntegral`.

This is the only genuine measure theory in blueprint items 14–17: a.e.-`v` `L²`-ness of the
position slices of `F` (`ae_memLp_torusSlice`, by Fubini for `L²`), a.e.-strong measurability of
the coefficient in `v` (`AEStronglyMeasurable.integral_prod_right'` after `Measure.prod_swap`),
and the Cauchy–Schwarz bound against the **unit** vector `mFourierLp 2 k` on the **probability**
torus followed by Tonelli in `v` (`memLp_mFourierCoeff_torusSlice`).  The constant is `1` and it
is `1` *because* of the mass-1 Haar convention (blueprint fork `F0-native`): on the box `Q_d` the
same step carries `(2π)^{d/2}` (tex A Lemma 2.3).  No `(2π)` appears anywhere in this file.

## Three disclosed divergences in `coeFn_Fcyl_slice_eq_fourierIntegral`

All three were signed off by the human on 2026-07-25 and none is a silent weakening.

0. **A.e.-in-`η`, exact in `k` (weakening (a), inherited from `coeFn_Fcyl_slice`).**  This
   module's headline equation is proved *from* `coeFn_Fcyl_slice` (item 14.23), so it carries the
   same a.e.-in-`η` caveat — see `Cylinder/Plancherel/Slice.lean`'s "Disclosed weakening (a)"
   section for why this is intrinsic to `Lp` classes, not a choice made here.

1. **Added hypothesis `Integrable f_k` (weakening (b)).**  The tex's inner formula
   `f̂(k, η) = ∫ f_k(v) e^{-iv·η} dv` converges absolutely only when `f_k ∈ L¹`, which the tex
   leaves implicit.  The hypothesis-free `L²` statement is `coeFn_Fcyl_slice` (item 14.23); this
   module's pointwise-integral upgrade needs the extra `Integrable` assumption.

2. **⚠ THE A1 PHASE-DILATION DIVERGENCE (weakening (d)) — read before using this lemma.**
   Mathlib's `𝓕` uses the kernel `e^{-2πi⟪v, η⟫}`, the source `.tex` uses `e^{-iv·η}`.  These are
   **not** related by a scalar constant: they differ by a *dilation of the frequency variable*,

   `f̂_tex(k, η) = 𝓕 f_k (η / 2π)`.

   So `coeFn_Fcyl_slice_eq_fourierIntegral` computes the *Mathlib-convention* velocity transform,
   and no downstream module may read it as the tex's `f̂` up to a bare constant.  Reconciling the
   two conventions — where the frequency dilation contributes `(2π)^n` and the position bridge
   `Internal.TorusBox` contributes `(2π)^{-d}`, together the tex's `(2π)^{n-d}` — is blueprint
   item 24, `plancherel_sourceNormalized`.  This is audit finding **A1**, already an accepted,
   human-signed-off divergence (see `VelocityFactor`'s module docstring for the full statement).

## Main declarations

* `ae_memLp_torusSlice` (14.24) — a.e. in `v`, the position slice of `F` is in `L²(T^d)`.
* `memLp_mFourierCoeff_torusSlice` (14.25) — the position coefficient field `v ↦ f_k(v)` is in
  `L²(dv)`, with constant `1`.
* `positionCoeff_eq_toLp` / **`coeFn_positionCoeff` (14.26)** — `positionCoeff d n k F` *is* the
  tex's `f_k`.
* `coeFn_Fcyl_slice_eq_fourierIntegral` (14.27) — the iterated-integral description of
  `(Fcyl d n F) (k, η)`, subject to the two divergences above.
-/

namespace CylinderFourier

open MeasureTheory ProductL2TensorDensity
open scoped ENNReal InnerProductSpace FourierTransform CylinderFourier

variable {d n : ℕ}

/-! ## Rewriting `mFourierCoeff` for the working measure -/

/-- `UnitAddTorus.mFourierCoeff` written against the instance-free `torusMeasure d`. -/
theorem mFourierCoeff_eq_integral_torusMeasure (h : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff h k
      = ∫ x, UnitAddTorus.mFourier (-k) x • h x ∂(torusMeasure d) := rfl

/-- `mFourierCoeff` only sees the a.e.-class of its argument (it is an integral). -/
theorem mFourierCoeff_congr_ae {h h' : UnitAddTorus (Fin d) → ℂ}
    (hae : h =ᵐ[torusMeasure d] h') (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff h k = UnitAddTorus.mFourierCoeff h' k := by
  rw [mFourierCoeff_eq_integral_torusMeasure, mFourierCoeff_eq_integral_torusMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-! ## Item 14.24 — Fubini for `L²`: the position slices are square integrable -/

/-- **Item 14.24.**  For almost every velocity `v`, the position slice `x ↦ F (x, v)` of a mixed
`L²` function is square integrable on the torus.  This is Fubini for `L²`, via
`memLp_two_iff_integrable_sq_norm` and `Integrable.prod_left_ae`. -/
theorem ae_memLp_torusSlice (F : CylinderL2 d n) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemLp (fun x => (F : Cylinder d n → ℂ) (x, v)) 2 (torusMeasure d) := by
  have hF : AEStronglyMeasurable ((F : Cylinder d n → ℂ))
      ((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← cylinderMeasure_eq_prod]
    exact Lp.aestronglyMeasurable F
  have hsq : Integrable (fun p => ‖(F : Cylinder d n → ℂ) p‖ ^ 2)
      ((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← cylinderMeasure_eq_prod]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  filter_upwards [hF.prodMk_right, hsq.prod_left_ae] with v hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-! ## Item 14.25 — the position coefficient field is square integrable -/

/-- A.e.-strong measurability of `v ↦ f_k(v)`.  The coefficient is a partial integral of the
strongly measurable integrand `(v, x) ↦ mFourier (-k) x • F (x, v)`, so
`AEStronglyMeasurable.integral_prod_right'` applies after swapping the two factors
(`Measure.prod_swap`). -/
theorem aestronglyMeasurable_mFourierCoeff_torusSlice (F : CylinderL2 d n) (k : Fin d → ℤ) :
    AEStronglyMeasurable
      (fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hcont : AEStronglyMeasurable
      (fun p : Cylinder d n => UnitAddTorus.mFourier (-k) p.1) (cylinderMeasure d n) :=
    ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).measurable.aestronglyMeasurable
  have h0 : AEStronglyMeasurable
      (fun p : Cylinder d n =>
        UnitAddTorus.mFourier (-k) p.1 • (F : Cylinder d n → ℂ) p) (cylinderMeasure d n) :=
    hcont.smul (Lp.aestronglyMeasurable F)
  have hmap : Measure.map Prod.swap
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (torusMeasure d))
      = cylinderMeasure d n := by
    rw [cylinderMeasure_eq_prod]
    exact Measure.prod_swap
  have h1 : AEStronglyMeasurable
      (fun p : Cylinder d n =>
        UnitAddTorus.mFourier (-k) p.1 • (F : Cylinder d n → ℂ) p)
      (Measure.map Prod.swap
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (torusMeasure d))) := by
    rw [hmap]
    exact h0
  exact (h1.comp_measurable measurable_swap).integral_prod_right'

/-- **Cauchy–Schwarz against a unit vector on a probability torus.**  The `k`-th position Fourier
coefficient of a torus `L²` function is bounded by its `L²` seminorm, with constant exactly `1` —
because `mFourierLp 2 k` is a unit vector for mass-1 Haar measure.  On the source `.tex`'s box
`Q_d` the same step would carry `(2π)^{d/2}`. -/
theorem enorm_mFourierCoeff_le_eLpNorm {h : UnitAddTorus (Fin d) → ℂ}
    (hh : MemLp h 2 (torusMeasure d)) (k : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff h k‖ₑ ≤ eLpNorm h 2 (torusMeasure d) := by
  have hco : UnitAddTorus.mFourierCoeff h k
      = ⟪(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)), hh.toLp h⟫_ℂ :=
    (mFourierCoeff_congr_ae (MemLp.coeFn_toLp hh).symm k).trans
      (mFourierCoeff_eq_inner (hh.toLp h) k)
  have hnorm : ‖UnitAddTorus.mFourierCoeff h k‖ ≤ ‖hh.toLp h‖ := by
    rw [hco]
    calc ‖⟪(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)), hh.toLp h⟫_ℂ‖
        ≤ ‖(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d))‖ * ‖hh.toLp h‖ :=
          norm_inner_le_norm _ _
      _ = ‖hh.toLp h‖ := by rw [norm_mFourierLp_eq_one, one_mul]
  calc ‖UnitAddTorus.mFourierCoeff h k‖ₑ
      ≤ ‖hh.toLp h‖ₑ := by
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal hnorm
    _ = eLpNorm h 2 (torusMeasure d) := Lp.enorm_toLp hh

/-- **Item 14.25.**  The position coefficient field `v ↦ f_k(v)` of a mixed `L²` function is
square integrable in `v`, with constant `1`: Cauchy–Schwarz slicewise
(`enorm_mFourierCoeff_le_eLpNorm`) followed by Tonelli in `v`. -/
theorem memLp_mFourierCoeff_torusSlice (F : CylinderL2 d n) (k : Fin d → ℤ) :
    MemLp (fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  have hbound : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k‖ₑ ^ 2
        ≤ ∫⁻ x, ‖(F : Cylinder d n → ℂ) (x, v)‖ₑ ^ 2 ∂(torusMeasure d) := by
    filter_upwards [ae_memLp_torusSlice F] with v hv
    calc ‖UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k‖ₑ ^ 2
        ≤ eLpNorm (fun x => (F : Cylinder d n → ℂ) (x, v)) 2 (torusMeasure d) ^ 2 := by
          gcongr
          exact enorm_mFourierCoeff_le_eLpNorm hv k
      _ = ∫⁻ x, ‖(F : Cylinder d n → ℂ) (x, v)‖ₑ ^ 2 ∂(torusMeasure d) :=
          eLpNorm_two_sq _ _ hv.aestronglyMeasurable
  have hmeas : AEMeasurable (fun p => ‖(F : Cylinder d n → ℂ) p‖ₑ ^ 2)
      ((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← cylinderMeasure_eq_prod]
    exact ((Lp.aestronglyMeasurable F).enorm).pow_const 2
  have htonelli : ∫⁻ v, (∫⁻ x, ‖(F : Cylinder d n → ℂ) (x, v)‖ₑ ^ 2 ∂(torusMeasure d))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
      = ∫⁻ p, ‖(F : Cylinder d n → ℂ) p‖ₑ ^ 2
          ∂((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (lintegral_prod_symm _ hmeas).symm
  have hfin : ∫⁻ p, ‖(F : Cylinder d n → ℂ) p‖ₑ ^ 2
      ∂((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ := by
    have hFmeas : AEStronglyMeasurable (F : Cylinder d n → ℂ)
        ((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
      Lp.aestronglyMeasurable F
    rw [← eLpNorm_two_sq _ _ hFmeas]
    exact ENNReal.pow_ne_top (Lp.memLp F).eLpNorm_ne_top
  have hsq : eLpNorm
      (fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ^ 2 ≠ ⊤ := by
    rw [eLpNorm_two_sq _ _ (aestronglyMeasurable_mFourierCoeff_torusSlice F k)]
    exact ne_top_of_le_ne_top hfin ((lintegral_mono_ae hbound).trans htonelli.le)
  refine lt_top_iff_ne_top.mpr fun htop => ?_
  rw [htop] at hsq
  simp at hsq

/-! ## Item 14.26 — `positionCoeff` *is* the tex's `f_k` -/

/-- The `k`-th position coefficient operator, applied to `F`, is the `L²` class of the concrete
coefficient field `v ↦ mFourierCoeff (F (·, v)) k`.

Proved by duality: for every `w : L²(dv)`,
`⟪positionCoeff k F, w⟫ = ⟪F, mFourierLp 2 k ⊗ w⟫` (the adjoint relation, item 14.19), and
unfolding both inner products as integrals and applying Fubini turns the right-hand side into
`∫ v, conj (f_k v) * w v`.  Item 14.25 is exactly what makes this legitimate without a truncation
argument. -/
theorem positionCoeff_eq_toLp (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ) :
    positionCoeff d n k F
      = (memLp_mFourierCoeff_torusSlice F k).toLp
          (fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k) := by
  set fk : EuclideanSpace ℝ (Fin n) → ℂ := fun v =>
    UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k with hfkdef
  have hfk : MemLp fk 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    memLp_mFourierCoeff_torusSlice F k
  refine ext_inner_right ℂ fun w => ?_
  set ek : Lp ℂ 2 (torusMeasure d) := UnitAddTorus.mFourierLp 2 k with hekdef
  -- The integrand of the right-hand inner product, in fully explicit form.
  set G : Cylinder d n → ℂ := fun p =>
    (starRingEnd ℂ) ((F : Cylinder d n → ℂ) p)
      * (UnitAddTorus.mFourier k p.1 * (w : EuclideanSpace ℝ (Fin n) → ℂ) p.2) with hGdef
  have hcoeEk : ∀ᵐ p ∂(cylinderMeasure d n),
      (ek : UnitAddTorus (Fin d) → ℂ) p.1 = UnitAddTorus.mFourier k p.1 :=
    (Measure.quasiMeasurePreserving_fst
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))).ae_eq
      (UnitAddTorus.coeFn_mFourierLp 2 k)
  have hae : (fun p : Cylinder d n =>
      ⟪(F : Cylinder d n → ℂ) p,
        ((tprodL2 ek w : CylinderL2 d n) : Cylinder d n → ℂ) p⟫_ℂ)
      =ᵐ[cylinderMeasure d n] G := by
    have h1 : ((tprodL2 ek w : CylinderL2 d n) : Cylinder d n → ℂ)
        =ᵐ[cylinderMeasure d n] fun p =>
          (ek : UnitAddTorus (Fin d) → ℂ) p.1 * (w : EuclideanSpace ℝ (Fin n) → ℂ) p.2 :=
      coeFn_tprodL2 ek w
    filter_upwards [h1, hcoeEk] with p hp1 hp2
    simp only [hGdef, RCLike.inner_apply, hp1, hp2]
    ring
  have hintInner : Integrable (fun p : Cylinder d n =>
      ⟪(F : Cylinder d n → ℂ) p,
        ((tprodL2 ek w : CylinderL2 d n) : Cylinder d n → ℂ) p⟫_ℂ) (cylinderMeasure d n) :=
    L2.integrable_inner F (tprodL2 ek w : CylinderL2 d n)
  have hintG : Integrable G (cylinderMeasure d n) := hintInner.congr hae
  -- the inner (position) integral is the conjugated coefficient
  have hinner : ∀ v : EuclideanSpace ℝ (Fin n),
      ∫ x, G (x, v) ∂(torusMeasure d) = (starRingEnd ℂ) (fk v) * (w : _ → ℂ) v := by
    intro v
    have hassoc : ∀ x : UnitAddTorus (Fin d), G (x, v)
        = ((starRingEnd ℂ) ((F : Cylinder d n → ℂ) (x, v)) * UnitAddTorus.mFourier k x)
            * (w : EuclideanSpace ℝ (Fin n) → ℂ) v := by
      intro x
      rw [hGdef]
      ring
    have hconj : ∫ x, (starRingEnd ℂ) ((F : Cylinder d n → ℂ) (x, v))
          * UnitAddTorus.mFourier k x ∂(torusMeasure d)
        = (starRingEnd ℂ) (fk v) := by
      have hc : (starRingEnd ℂ) (∫ x, UnitAddTorus.mFourier (-k) x
            • (F : Cylinder d n → ℂ) (x, v) ∂(torusMeasure d))
          = ∫ x, (starRingEnd ℂ) (UnitAddTorus.mFourier (-k) x
            • (F : Cylinder d n → ℂ) (x, v)) ∂(torusMeasure d) := integral_conj.symm
      simp only [hfkdef]
      rw [mFourierCoeff_eq_integral_torusMeasure, hc]
      refine integral_congr_ae (Filter.EventuallyEq.of_eq (funext fun x => ?_))
      simp only [smul_eq_mul, map_mul, UnitAddTorus.mFourier_neg, Complex.conj_conj]
      ring
    calc ∫ x, G (x, v) ∂(torusMeasure d)
        = ∫ x, ((starRingEnd ℂ) ((F : Cylinder d n → ℂ) (x, v))
              * UnitAddTorus.mFourier k x)
            * (w : EuclideanSpace ℝ (Fin n) → ℂ) v ∂(torusMeasure d) := by
          simp only [hassoc]
      _ = (∫ x, (starRingEnd ℂ) ((F : Cylinder d n → ℂ) (x, v))
              * UnitAddTorus.mFourier k x ∂(torusMeasure d))
            * (w : EuclideanSpace ℝ (Fin n) → ℂ) v := integral_mul_const _ _
      _ = (starRingEnd ℂ) (fk v) * (w : EuclideanSpace ℝ (Fin n) → ℂ) v := by rw [hconj]
  calc ⟪positionCoeff d n k F, w⟫_ℂ
      = ⟪(F : Lp ℂ 2 ((torusMeasure d).prod
            (volume : Measure (EuclideanSpace ℝ (Fin n))))), tprodL2 ek w⟫_ℂ :=
        inner_positionCoeff F k w
    _ = ∫ p, ⟪(F : Cylinder d n → ℂ) p,
          ((tprodL2 ek w : CylinderL2 d n) : Cylinder d n → ℂ) p⟫_ℂ
            ∂(cylinderMeasure d n) := L2.inner_def F (tprodL2 ek w : CylinderL2 d n)
    _ = ∫ p, G p ∂(cylinderMeasure d n) := integral_congr_ae hae
    _ = ∫ v, ∫ x, G (x, v) ∂(torusMeasure d)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
        rw [cylinderMeasure_eq_prod] at hintG ⊢
        exact integral_prod_symm G hintG
    _ = ∫ v, (starRingEnd ℂ) (fk v) * (w : EuclideanSpace ℝ (Fin n) → ℂ) v
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by simp only [hinner]
    _ = ⟪hfk.toLp fk, w⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hfk] with v hv
        rw [RCLike.inner_apply, hv]
        ring

/-- **Item 14.26.**  `positionCoeff d n k F` is, almost everywhere in the velocity variable, the
source `.tex`'s position Fourier coefficient
`f_k(v) = mFourierCoeff (F (·, v)) k = (2π)^{-d} ∫_{Q_d} F(x, v) e^{-ik·x} dx`
(the last step by `Internal.TorusBox.mFourierCoeff_eq_boxFourierCoeff`, blueprint item 4) — with
**no residual constant**. -/
theorem coeFn_positionCoeff (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ) :
    (positionCoeff d n k F : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] fun v =>
        UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k := by
  rw [positionCoeff_eq_toLp]
  exact MemLp.coeFn_toLp (memLp_mFourierCoeff_torusSlice F k)

/-! ## Item 14.27 — the iterated-integral description of the mixed coefficient -/

/-- **Item 14.27.**  The mixed coefficient of `F` at the lattice point `k` is, a.e. in the
velocity frequency, the Fourier integral of the position coefficient field `f_k`:

`(Fcyl d n F) (k, η) = 𝓕 f_k η`,  where  `f_k v = mFourierCoeff (F (·, v)) k`.

Together with `coeFn_positionCoeff` this is the source `.tex`'s iterated integral
"periodic coefficient in `x`, then the velocity transform".

**Two disclosed divergences** (both human-approved 2026-07-25; see the module docstring).
1. The hypothesis `hint : Integrable f_k` is added: the tex's `∫ f_k(v) e^{-iv·η} dv` converges
   absolutely only for `f_k ∈ L¹`.  The hypothesis-free `L²` statement is `coeFn_Fcyl_slice`.
2. **⚠ A1.** `𝓕` is Mathlib's `e^{-2πi⟪v, η⟫}` transform, the tex's is `e^{-iv·η}`; they differ
   by the frequency *dilation* `f̂_tex(k, η) = 𝓕 f_k (η / 2π)`, **not** by a constant.  Do not
   read this equation as the tex's `f̂` up to a scalar; the reconciliation is blueprint item 24. -/
theorem coeFn_Fcyl_slice_eq_fourierIntegral (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ)
    (hint : Integrable
      (fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k)
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fun η => (Fcyl d n F : CoeffIndex d n → ℂ) (k, η)) =ᵐ[volume]
      𝓕 fun v => UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k := by
  have hfk : MemLp (fun v =>
      UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := memLp_mFourierCoeff_torusSlice F k
  have hstep : (Plancherel.VelocityFactor.velocityFtₗᵢ n (positionCoeff d n k F)
        : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] 𝓕 fun v =>
        UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k := by
    rw [positionCoeff_eq_toLp]
    exact Plancherel.VelocityFactor.velocityFtₗᵢ_coeFn_ae_eq_fourierIntegral n hint hfk
  exact (coeFn_Fcyl_slice d n F k).trans hstep

end CylinderFourier
