import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Transform
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Slice operators, and the coefficient formula for a *general* cylinder function

Blueprint item 14B — the mathematical core of item 14.  Item 13 (`TensorAssembly`) computes the
mixed coefficient only on *elementary tensors*.  For a general `F : CylinderL2 d n` there is no
absolutely convergent double integral to write down: the velocity leg is an `L²`-Plancherel
extension, not an integral.  The honest general answer, matching the source `.tex`'s own two-step
phrasing ("source-normalized periodic coefficient in `x`, **followed by** the velocity
transform"), is a *composition of two bounded operators*:

`coeffSlice_Fcyl : coeffSlice d n k (Fcyl d n F) = velocityFtₗᵢ n (positionCoeff d n k F)`

**for every `F`, every `k`, and every pair `(d, n)`** — no hypothesis on `F`, no constant, no
`n = d`.  That is blueprint item 14.22 and the headline result of this module.

## The two new operators

* `coeffSlice d n k : CoeffL2 d n →L[ℂ] L²(dη)` — evaluate a coefficient field at the lattice
  point `k`.  Bounded with constant `1`, and — the asymmetry that makes the coefficient side
  easy — **exact in `k`, not merely a.e.**: counting measure has no nonempty null set
  (`MeasureTheory.ae_count_iff`), so `ae_slice_of_ae_coeffMeasure` upgrades "`count`-a.e. `k`" to
  "`∀ k`" and the `k`-slice of an `Lp` class is representative-independent.
* `positionCoeff d n k : CylinderL2 d n →L[ℂ] L²(dv)` — the `k`-th position Fourier coefficient,
  fibrewise in the velocity variable.

`positionCoeff` needs **no measure theory to construct**: it is the Hilbert-space adjoint of the
elementary-tensor injection `g ↦ e_k ⊗ g`, which item 6 exposes as the continuous linear map
`Internal.TensorTransport.tprodL2RightCLM`.  Boundedness with constant `1` is then free
(`ContinuousLinearMap.adjoint` is a semilinear isometric equivalence, and
`‖UnitAddTorus.mFourierLp 2 k‖ = 1` by `UnitAddTorus.orthonormal_mFourier`), and its defining
equation on tensors, `positionCoeff_tprodL2`, is two inner-product rewrites.  Item 14.22 then
follows from item 6's `ext_of_tprodL2`: both sides are continuous linear maps in `F` that agree
on elementary tensors.  No Fubini, no re-run density argument, no Cauchy–Schwarz.

Together with `positionCoeff_tprodL2`, `Internal.TensorTransport.ext_of_tprodL2` pins
`positionCoeff` down uniquely, so the choice of the adjoint construction is invisible
downstream.

## Disclosed weakening (a) — `coeFn_Fcyl_slice` is a.e. in `η`, exactly in `k`

`coeFn_Fcyl_slice` (item 14.23) is the pointwise answer to "what is `(Fcyl d n F) (k, η)`": it
holds **for every `k`** and **for a.e. `η`**.  The a.e.-in-`η` is not a choice and not a
weakening of anything provable: `Lp` elements *are* a.e.-equivalence classes and the velocity leg
is an `L²`-density extension, so no everywhere-in-`η` statement exists.  (Human-approved
weakening (a), 2026-07-25.)

## Scope

`positionCoeff` is characterized here only *abstractly* (by `positionCoeff_tprodL2` plus item 6's
uniqueness).  Its identification with the source `.tex`'s concrete integral
`f_k(v) = (2π)^{-d} ∫_{Q_d} F(x, v) e^{-ik·x} dx` is blueprint item 14C,
`AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.CoeffIntegral`.

## Main declarations

* `ae_slice_of_ae_coeffMeasure` (14.9), `memLp_coeffSlice` (14.10) — slicing infrastructure.
* `coeffSlice` (14.11), `coeFn_coeffSlice` (14.12), `norm_coeffSlice_le` (14.13),
  `coeffSlice_tprodL2` (14.14).
* `normSq_eq_tsum_normSq_coeffSlice` (14.16) — the `ℓ²_k L²_η` unpacking of the coefficient norm;
  `eq_of_forall_coeffSlice_eq` (14.17) — slices determine a coefficient field.
* `mFourierCoeff_eq_inner` (14.18) — the position coefficient as an inner product against the
  unit vector `mFourierLp 2 k` (mass-1 Haar: no `(2π)^d`).
* `positionCoeff` (14.19), `positionCoeff_tprodL2` (14.20), `norm_positionCoeff_le` (14.21).
* **`coeffSlice_Fcyl` (14.22)** and `coeFn_Fcyl_slice` (14.23).
-/

namespace CylinderFourier

open MeasureTheory ProductL2TensorDensity
open scoped ENNReal InnerProductSpace CylinderFourier

variable {d n : ℕ}

/-! ## Item 14.9 — slicing an a.e. statement on `coeffMeasure`

On the `count` leg "almost every" *is* "every", so a coefficient-field slice at a lattice point
carries no a.e. caveat in `k`. -/

/-- **Item 14.9.**  An a.e. statement for `coeffMeasure d n = count ⊗ volume` slices to an
a.e. statement in the velocity frequency at **every** lattice point `k` — not merely at
`count`-a.e. `k`, because counting measure has no nonempty null set
(`MeasureTheory.ae_count_iff`). -/
theorem ae_slice_of_ae_coeffMeasure {P : CoeffIndex d n → Prop}
    (h : ∀ᵐ p ∂(coeffMeasure d n), P p) (k : Fin d → ℤ) :
    ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P (k, η) := by
  rw [coeffMeasure_eq_prod] at h
  exact Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod h) k

/-- The `k`-slice of (the canonical representative of) a coefficient field is
a.e.-strongly-measurable, for **every** `k`.  Obtained from
`MeasureTheory.AEStronglyMeasurable.prodMk_left` and item 14.9's `count`-leg upgrade, so no
explicit strongly measurable representative has to be chosen by hand. -/
theorem aestronglyMeasurable_coeffSlice (a : CoeffL2 d n) (k : Fin d → ℤ) :
    AEStronglyMeasurable (fun η => (a : CoeffIndex d n → ℂ) (k, η))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h : AEStronglyMeasurable ((a : CoeffIndex d n → ℂ))
      ((Measure.count : Measure (Fin d → ℤ)).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← coeffMeasure_eq_prod]
    exact Lp.aestronglyMeasurable a
  exact Measure.ae_count_iff.mp h.prodMk_left k

/-! ## Item 14.9b — the two directions between fibrewise and product measurability

`coeffMeasure d n = count ⊗ volume` has a **countable, discrete** first factor, so measurability
against the product measure and measurability of every velocity-frequency slice are equivalent —
with no null-set caveat in `k`, for the reason item 14.9 gives. Both directions are stated because
consumers come in both shapes: an `Lp`-based hypothesis is product-level, while every fibrewise
convolution/shear estimate produces the slice form. -/

/-- **Every slice of a product-measurable coefficient field is measurable, at every `k`.**
`AEStronglyMeasurable.prodMk_left` gives it for `count`-a.e. `k`, and counting measure has no
nonempty null set (`MeasureTheory.Measure.ae_count_iff`), so "a.e. `k`" is "every `k`". The raw
function analogue of `aestronglyMeasurable_coeffSlice`, which says this for an `Lp` class. -/
theorem aestronglyMeasurable_slice_of_coeffMeasure {a : CoeffIndex d n → ℂ}
    (h : AEStronglyMeasurable a (coeffMeasure d n)) (k : Fin d → ℤ) :
    AEStronglyMeasurable (fun η => a (k, η))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [coeffMeasure_eq_prod] at h
  exact Measure.ae_count_iff.mp h.prodMk_left k

/-- **The converse of `ae_slice_of_ae_coeffMeasure` at the level of measurability**: fibrewise
a.e.-strong measurability in the velocity frequency, at **every** lattice point, implies
a.e.-strong measurability against `coeffMeasure d n` itself.

This is the one direction that is *not* formal. It uses two special features of `coeffMeasure`, and
fails for a general product measure:

* the lattice factor is **countable with measurable singletons**, so gluing a strongly measurable
  representative `g k` per slice produces a jointly measurable function
  (`measurable_from_prod_countable_right`, plus `stronglyMeasurable_iff_measurable` for the
  second-countable codomain `ℂ`); and
* the disagreement set is contained in `⋃_k {k} ×ˢ N_k` with `volume (N_k) = 0`, a **countable**
  union of product-null sets, so `Measure.prod_prod` and `measure_iUnion_null` finish.

Consequently no measurability of the original `a` is assumed anywhere, and the conclusion is
genuinely stronger than the hypothesis is syntactically: it is the product-measure form that
`memLp_coeffMeasure_of_tsum_lintegral_lt_top`, `weightedCoeffSq_add_le` and every `Lp`-based
statement consume, while shear and convolution estimates only ever produce the fibrewise form.

Landau-damping-free: nothing here mentions a weight, a shear or a profile. -/
theorem aestronglyMeasurable_coeffMeasure_of_forall_slice {a : CoeffIndex d n → ℂ}
    (h : ∀ k : Fin d → ℤ, AEStronglyMeasurable (fun η => a (k, η))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable a (coeffMeasure d n) := by
  classical
  choose g hg hae using h
  refine ⟨fun p => g p.1 p.2, ?_, ?_⟩
  · rw [stronglyMeasurable_iff_measurable]
    exact measurable_from_prod_countable_right fun k => (hg k).measurable
  · have hnull : ∀ k : Fin d → ℤ,
        (volume : Measure (EuclideanSpace ℝ (Fin n))) {η | ¬ a (k, η) = g k η} = 0 :=
      fun k => hae k
    have hsub : {p : CoeffIndex d n | ¬ a p = g p.1 p.2}
        ⊆ ⋃ k : Fin d → ℤ, {k} ×ˢ {η | ¬ a (k, η) = g k η} := by
      intro p hp
      exact Set.mem_iUnion.2 ⟨p.1, ⟨rfl, hp⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun k => ?_
    rw [coeffMeasure_eq_prod, Measure.prod_prod, hnull k, mul_zero]

/-! ## Fubini/Tonelli for `coeffMeasure`, in `ℝ≥0∞`

The `ℝ≥0∞`-valued companion of item 10's `integral_coeffMeasure_eq_tsum_integral`.  Stated with
`∫⁻` so that no integrability side condition is needed; this is what both the slice bound
(item 14.10) and the synthesis criterion (item 17.2) consume. -/

/-- **Tonelli for `coeffMeasure`.**  A lower Lebesgue integral against `count ⊗ volume` is the
lattice sum of the velocity-frequency lower integrals.  No constant: `count` gives unit mass to
each lattice point. -/
theorem lintegral_coeffMeasure_eq_tsum_lintegral {f : CoeffIndex d n → ℝ≥0∞}
    (hf : AEMeasurable f (coeffMeasure d n)) :
    ∫⁻ p, f p ∂(coeffMeasure d n)
      = ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), f (k, η) := by
  rw [coeffMeasure_eq_prod] at hf ⊢
  rw [lintegral_prod _ hf, lintegral_count]

/-- `eLpNorm` at the exponent `2`, in the `∫⁻ ‖·‖ₑ ^ 2` form the slice estimates use. -/
theorem eLpNorm_two_eq_rpow_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  norm_num [ENNReal.rpow_two]

/-- The squared `L²` seminorm as a lower Lebesgue integral. -/
theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_two_eq_rpow_lintegral μ f hf, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

/-- The single-`k` term of the Tonelli expansion is dominated by the whole coefficient
integral.  This is the `ℓ²_k L²_η` slice bound, with constant `1`. -/
theorem lintegral_enorm_sq_coeffSlice_le (a : CoeffL2 d n) (k : Fin d → ℤ) :
    ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖(a : CoeffIndex d n → ℂ) (k, η)‖ₑ ^ 2
      ≤ ∫⁻ p, ‖(a : CoeffIndex d n → ℂ) p‖ₑ ^ 2 ∂(coeffMeasure d n) := by
  have hmeas : AEMeasurable (fun p => ‖(a : CoeffIndex d n → ℂ) p‖ₑ ^ 2) (coeffMeasure d n) :=
    ((Lp.aestronglyMeasurable a).enorm).pow_const 2
  rw [lintegral_coeffMeasure_eq_tsum_lintegral hmeas]
  exact le_tsum (fun j : Fin d → ℤ => ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a (j, η)‖ₑ ^ 2) k

/-- **The slice bound, constant `1`.**  Slicing a coefficient field at a lattice point does not
increase the `L²` seminorm. -/
theorem eLpNorm_coeffSlice_le (a : CoeffL2 d n) (k : Fin d → ℤ) :
    eLpNorm (fun η => (a : CoeffIndex d n → ℂ) (k, η)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ≤ eLpNorm ((a : CoeffIndex d n → ℂ)) 2 (coeffMeasure d n) := by
  rw [eLpNorm_two_eq_rpow_lintegral _ _ (aestronglyMeasurable_coeffSlice a k),
    eLpNorm_two_eq_rpow_lintegral _ _ (Lp.aestronglyMeasurable a)]
  exact ENNReal.rpow_le_rpow (lintegral_enorm_sq_coeffSlice_le a k) (by norm_num)

/-! ## Items 14.10–14.14 — the coefficient slice operator -/

/-- **Item 14.10.**  Every lattice slice of a coefficient field is square integrable in the
velocity frequency. -/
theorem memLp_coeffSlice (a : CoeffL2 d n) (k : Fin d → ℤ) :
    MemLp (fun η => (a : CoeffIndex d n → ℂ) (k, η)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (lt_of_le_of_lt (eLpNorm_coeffSlice_le a k) (Lp.memLp a).eLpNorm_lt_top)

/-- The slice bound in the shape `LinearMap.mkContinuous` consumes. -/
theorem norm_toLp_coeffSlice_le (a : CoeffL2 d n) (k : Fin d → ℤ) :
    ‖(memLp_coeffSlice a k).toLp (fun η => (a : CoeffIndex d n → ℂ) (k, η))‖ ≤ 1 * ‖a‖ := by
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp a).eLpNorm_ne_top (eLpNorm_coeffSlice_le a k)

/-- **Item 14.11.  The coefficient slice operator.**  `coeffSlice d n k a` is the velocity-
frequency function `η ↦ a (k, η)`, as an element of `L²(dη)`; a continuous linear map of norm at
most `1` (see `norm_coeffSlice_le`).  Its working surface is `coeFn_coeffSlice`. -/
noncomputable def coeffSlice (d n : ℕ) (k : Fin d → ℤ) :
    CoeffL2 d n →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun a => (memLp_coeffSlice a k).toLp _
      map_add' := fun a b => by
        refine Lp.ext ?_
        have h5 := ae_slice_of_ae_coeffMeasure (Lp.coeFn_add a b) k
        simp only [Pi.add_apply] at h5
        filter_upwards [MemLp.coeFn_toLp (memLp_coeffSlice (a + b) k),
          Lp.coeFn_add ((memLp_coeffSlice a k).toLp _) ((memLp_coeffSlice b k).toLp _),
          MemLp.coeFn_toLp (memLp_coeffSlice a k), MemLp.coeFn_toLp (memLp_coeffSlice b k),
          h5] with η h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c a => by
        refine Lp.ext ?_
        have h4 := ae_slice_of_ae_coeffMeasure (Lp.coeFn_smul c a) k
        simp only [Pi.smul_apply] at h4
        filter_upwards [MemLp.coeFn_toLp (memLp_coeffSlice (c • a) k),
          Lp.coeFn_smul c ((memLp_coeffSlice a k).toLp _),
          MemLp.coeFn_toLp (memLp_coeffSlice a k), h4] with η h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4] } 1
    fun a => norm_toLp_coeffSlice_le a k

/-- **Item 14.12.  The working surface of `coeffSlice`**: it is a.e. the pointwise slice. -/
theorem coeFn_coeffSlice (a : CoeffL2 d n) (k : Fin d → ℤ) :
    (coeffSlice d n k a : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] fun η => (a : CoeffIndex d n → ℂ) (k, η) :=
  MemLp.coeFn_toLp (memLp_coeffSlice a k)

/-- **Item 14.13.  The slice bound, constant `1`, uniform in `k`, `d` and `n`.** -/
theorem norm_coeffSlice_le (a : CoeffL2 d n) (k : Fin d → ℤ) : ‖coeffSlice d n k a‖ ≤ ‖a‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_coeffSlice a k)]
  exact ENNReal.toReal_mono (Lp.memLp a).eLpNorm_ne_top (eLpNorm_coeffSlice_le a k)

/-- **Item 14.14.  The defining equation of `coeffSlice` on elementary tensors.** -/
theorem coeffSlice_tprodL2 (a : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)))
    (b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (k : Fin d → ℤ) :
    coeffSlice d n k (tprodL2 a b) = (a : (Fin d → ℤ) → ℂ) k • b := by
  refine Lp.ext ?_
  have hprod : ((tprodL2 a b : CoeffL2 d n) : CoeffIndex d n → ℂ)
      =ᵐ[coeffMeasure d n] fun p =>
        (a : (Fin d → ℤ) → ℂ) p.1 * (b : EuclideanSpace ℝ (Fin n) → ℂ) p.2 :=
    coeFn_tprodL2 a b
  have hslice : (fun η => ((tprodL2 a b : CoeffL2 d n) : CoeffIndex d n → ℂ) (k, η))
      =ᵐ[volume] fun η =>
        (a : (Fin d → ℤ) → ℂ) k * (b : EuclideanSpace ℝ (Fin n) → ℂ) η :=
    ae_slice_of_ae_coeffMeasure hprod k
  refine (coeFn_coeffSlice (tprodL2 a b) k).trans (hslice.trans ?_)
  filter_upwards [Lp.coeFn_smul ((a : (Fin d → ℤ) → ℂ) k) b] with η h3
  rw [h3, Pi.smul_apply, smul_eq_mul]

/-! ## Items 14.16–14.17 — the `ℓ²_k L²_η` unpacking

Item 14.15 (the squared `L²` norm as an integral of squared pointwise norms) is not
cylinder-specific and now lives as `normSq_L2_eq_integral` in `Cylinder/MixedL2.lean` (hoisted
per audit finding B1, items 14–17 — it used to be duplicated here). -/

/-- Each squared slice norm is the velocity-frequency integral of the squared coefficient. -/
theorem normSq_coeffSlice_eq_integral (a : CoeffL2 d n) (k : Fin d → ℤ) :
    ‖coeffSlice d n k a‖ ^ 2
      = ∫ η : EuclideanSpace ℝ (Fin n), ‖(a : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 := by
  rw [normSq_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coeffSlice a k] with η hη
  rw [hη]

/-- **Item 14.16.**  The coefficient `L²` norm is the `ℓ²_k` sum of the squared `L²_η` slice
norms — the source `.tex`'s coefficient functional `𝓜(a) = ∑ₖ ‖a(k, ·)‖²_{L²}`, with no
constant. -/
theorem normSq_eq_tsum_normSq_coeffSlice (a : CoeffL2 d n) :
    ‖a‖ ^ 2 = ∑' k : Fin d → ℤ, ‖coeffSlice d n k a‖ ^ 2 := by
  rw [coeffL2_normSq_eq_tsum_integral a]
  exact (tsum_congr fun k => normSq_coeffSlice_eq_integral a k).symm

/-- **Item 14.17.  Slices determine a coefficient field.** -/
theorem eq_of_forall_coeffSlice_eq {a b : CoeffL2 d n}
    (h : ∀ k : Fin d → ℤ, coeffSlice d n k a = coeffSlice d n k b) : a = b := by
  have hzero : ∀ k : Fin d → ℤ, coeffSlice d n k (a - b) = 0 := by
    intro k
    rw [map_sub, h k, sub_self]
  have hnorm : ‖a - b‖ ^ 2 = 0 := by
    rw [normSq_eq_tsum_normSq_coeffSlice (a - b)]
    simp only [hzero, norm_zero]
    simp
  have : ‖a - b‖ = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm
    exact this
  rw [← sub_eq_zero]
  exact norm_eq_zero.mp this

/-! ## Items 14.18–14.21 — the position coefficient operator -/

/-- **Item 14.18.**  The position Fourier coefficient is the inner product against the Fourier
mode `UnitAddTorus.mFourierLp 2 k`, which is a **unit** vector for mass-1 Haar measure
(`UnitAddTorus.orthonormal_mFourier`) — this is where the absence of any `(2π)^d` is decided.
It is what makes the adjoint definition of `positionCoeff` agree with the source `.tex`'s
coefficient. -/
theorem mFourierCoeff_eq_inner (f : Lp ℂ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k
      = ⟪(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)), f⟫_ℂ := by
  let f' : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := f
  calc
    UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k =
        UnitAddTorus.mFourierBasis.repr f' k := (UnitAddTorus.mFourierBasis_repr f' k).symm
    _ = ⟪UnitAddTorus.mFourierBasis k, f'⟫_ℂ := UnitAddTorus.mFourierBasis.repr_apply_apply f' k
    _ = ⟪(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)), f⟫_ℂ :=
      congrArg (fun w => ⟪w, f'⟫_ℂ) (congrFun UnitAddTorus.coe_mFourierBasis k)

/-- The Fourier modes are unit vectors (mass-1 Haar). -/
theorem norm_mFourierLp_eq_one (d : ℕ) (k : Fin d → ℤ) :
    ‖(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d))‖ = 1 :=
  UnitAddTorus.orthonormal_mFourier.norm_eq_one k

/-- **Item 14.19.  The position Fourier coefficient operator.**  `positionCoeff d n k F` is the
`k`-th position Fourier coefficient of `F`, fibrewise in the velocity variable, as an element of
`L²(dv)`.

Constructed as the Hilbert-space **adjoint** of the elementary-tensor injection
`g ↦ mFourierLp 2 k ⊗ g` (item 6's `Internal.TensorTransport.tprodL2RightCLM`).  This costs no
measure theory: boundedness with constant `1` is `norm_positionCoeff_le`.  The construction is
invisible downstream — `positionCoeff_tprodL2` plus item 6's `ext_of_tprodL2` characterize
`positionCoeff` uniquely.  Its concrete integral form is `coeFn_positionCoeff` in the
`CoeffIntegral` module. -/
noncomputable def positionCoeff (d n : ℕ) (k : Fin d → ℤ) :
    CylinderL2 d n →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ContinuousLinearMap.adjoint
    (Internal.TensorTransport.tprodL2RightCLM
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)))

/-- **The defining adjoint relation of `positionCoeff`.**  Pairing `positionCoeff d n k F`
against `w : L²(dv)` is pairing `F` against the elementary tensor `mFourierLp 2 k ⊗ w`.  This is
the whole content of the construction; everything else about `positionCoeff` is derived from
it. -/
theorem inner_positionCoeff (F : CylinderL2 d n) (k : Fin d → ℤ)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪positionCoeff d n k F, w⟫_ℂ
      = ⟪(F : Lp ℂ 2 ((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n))))),
          tprodL2 (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)) w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- **Item 14.20.  The defining equation of `positionCoeff` on elementary tensors.**  On `f ⊗ g`
the `k`-th position coefficient is `mFourierCoeff f k • g` — the tex's `f_k`, in mass-1
normalization. -/
theorem positionCoeff_tprodL2 (f : Lp ℂ 2 (torusMeasure d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (k : Fin d → ℤ) :
    positionCoeff d n k (tprodL2 f g)
      = UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k • g := by
  refine ext_inner_right ℂ fun w => ?_
  have hpair : ⟪positionCoeff d n k (tprodL2 f g), w⟫_ℂ
      = ⟪f, (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d))⟫_ℂ * ⟪g, w⟫_ℂ := by
    exact (inner_positionCoeff (d := d) (n := n) (tprodL2 f g) k w).trans
      (inner_tprodL2 f (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)) g w)
  rw [hpair, inner_smul_left, mFourierCoeff_eq_inner]
  exact congrArg (fun z : ℂ => z * ⟪g, w⟫_ℂ)
    (inner_conj_symm (𝕜 := ℂ) f (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d))).symm

/-- **Item 14.21.  The position-coefficient bound, constant `1`.**  Uniform in `k`, `d` and `n`:
the constant is the literal `1`, bound *before* `k`, so no `∀ k, ∃ C` inversion is possible. -/
theorem norm_positionCoeff_le (F : CylinderL2 d n) (k : Fin d → ℤ) :
    ‖positionCoeff d n k F‖ ≤ ‖F‖ := by
  set A := Internal.TensorTransport.tprodL2RightCLM
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d)) with hA
  have hop : ‖positionCoeff d n k‖ ≤ 1 := by
    have hadj : ‖positionCoeff d n k‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
    rw [hadj, hA]
    calc ‖Internal.TensorTransport.tprodL2RightCLM
            (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d))‖
        ≤ ‖(UnitAddTorus.mFourierLp 2 k : Lp ℂ 2 (torusMeasure d))‖ :=
          LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
      _ = 1 := norm_mFourierLp_eq_one d k
  calc ‖positionCoeff d n k F‖ ≤ ‖positionCoeff d n k‖ * ‖F‖ :=
        (positionCoeff d n k).le_opNorm F
    _ ≤ 1 * ‖F‖ := by gcongr
    _ = ‖F‖ := one_mul _

/-! ## Items 14.22–14.23 — the general-`F` coefficient formula -/

/-- **Item 14.22 — the crux of item 14.**  For **every** `F : CylinderL2 d n` and **every**
lattice point `k`, the `k`-slice of the mixed transform `Fcyl d n F` is the velocity Fourier
transform of the `k`-th position Fourier coefficient of `F`:

`coeffSlice d n k (Fcyl d n F) = velocityFtₗᵢ n (positionCoeff d n k F)`.

This is the source `.tex`'s two-step description of the mixed coefficient ("periodic coefficient
in `x`, then the velocity transform") in the mass-1/unitary normalization, and it is the
general-`F` statement that item 13's `coeFn_tensorₗᵢ_tprodL2` explicitly did not provide.  No
hypothesis on `F`, no constant, no `n = d`.

Proof: both sides are continuous linear maps in `F`, so `ext_of_tprodL2` (item 6) reduces the
claim to elementary tensors, where it is `Fcyl_tprodL2` + `coeffSlice_tprodL2` on the left and
`positionCoeff_tprodL2` + `map_smul` on the right. -/
theorem coeffSlice_Fcyl (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ) :
    coeffSlice d n k (Fcyl d n F)
      = Plancherel.VelocityFactor.velocityFtₗᵢ n (positionCoeff d n k F) := by
  have key : (coeffSlice d n k).comp (Fcyl d n).toLinearIsometry.toContinuousLinearMap
      = ((Plancherel.VelocityFactor.velocityFtₗᵢ n).toLinearIsometry.toContinuousLinearMap).comp
          (positionCoeff d n k) := by
    refine Internal.TensorTransport.ext_of_tprodL2 (μ := torusMeasure d)
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) fun f g => ?_
    change coeffSlice d n k (Fcyl d n (tprodL2 f g))
      = Plancherel.VelocityFactor.velocityFtₗᵢ n (positionCoeff d n k (tprodL2 f g))
    rw [Fcyl_tprodL2, coeffSlice_tprodL2, Plancherel.TorusFactor.torusReprₗᵢ_apply_apply,
      positionCoeff_tprodL2, map_smul]
  exact congrFun (congrArg (fun S : CylinderL2 d n →L[ℂ] _ => (S : _ → _)) key) F

/-- **Item 14.23.  The pointwise general-`F` coefficient formula.**  For every `k` and a.e. `η`,
the mixed coefficient `(Fcyl d n F) (k, η)` is the velocity Fourier transform, evaluated at `η`,
of the `k`-th position Fourier coefficient of `F`.

The "a.e. in `η`" is intrinsic, not a weakening: `Lp` elements are a.e.-classes and the velocity
leg is an `L²`-density extension (human-approved weakening (a), 2026-07-25).  In `k` the
statement is exact. -/
theorem coeFn_Fcyl_slice (d n : ℕ) (F : CylinderL2 d n) (k : Fin d → ℤ) :
    (fun η => (Fcyl d n F : CoeffIndex d n → ℂ) (k, η)) =ᵐ[volume]
      (Plancherel.VelocityFactor.velocityFtₗᵢ n (positionCoeff d n k F)
        : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have h := coeFn_coeffSlice (Fcyl d n F) k
  rw [coeffSlice_Fcyl] at h
  exact h.symm

end CylinderFourier
