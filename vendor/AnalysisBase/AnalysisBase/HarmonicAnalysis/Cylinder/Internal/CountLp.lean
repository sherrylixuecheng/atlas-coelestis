import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Internal bridge: little-`ℓ²` ↔ `L²` for the counting measure

**Internal implementation detail** of the cylinder-Fourier foundation.

Mathlib (`v4.29.1`) has **no** equivalence between `lp` (discrete little-`ℓᵖ`, indexed by a
type) and `MeasureTheory.Lp` for the counting measure — this is an explicit open TODO in
`Mathlib/Analysis/Normed/Lp/LpEquiv.lean`:

> `TODO`: Equivalence between `lp` and `MeasureTheory.Lp`, for `f : α → E` (i.e. functions
> rather than pi-types) and the counting measure on `α`.

The cylinder-Fourier foundation needs it in the `p = 2` case: `HilbertBasis.repr` (hence
`UnitAddTorus.mFourierBasis.repr`) lands in `ℓ²(ι, 𝕜) = lp (fun _ : ι => 𝕜) 2`, whereas the
coefficient space `CylinderFourier.CoeffL2` is an `Lp` over the *product* measure
`count ⊗ volume`.  Routing the torus factor through this bridge is what lets the Plancherel
assembly (blueprint item 13) be a single application of the generic product-`L²` tensor
transport `CylinderFourier.Internal.TensorTransport.tensorTransportₗᵢ`, instead of a bespoke
argument mixing a discrete `lp` with a measure-theoretic `Lp`.

## Hypotheses

`ι` is countable with measurable singletons (hence `DiscreteMeasurableSpace`, so *every*
function `ι → E` is strongly measurable and every `count`-a.e. statement is a pointwise one).
This covers the frequency lattice `Fin d → ℤ`.

## Main declarations

* `memLp_two_count_iff : MemLp f 2 count ↔ Memℓp f 2` — the two square-summability conditions
  agree.
* `countLpₗᵢ : lp (fun _ : ι => E) 2 ≃ₗᵢ[𝕜] Lp E 2 (count : Measure ι)`.
* `countLpₗᵢ_apply_apply` / `countLpₗᵢ_symm_apply_apply` — both directions are the identity on
  underlying functions (not merely a.e.), via `eq_of_ae_eq_count`.

This file must not import any weight, multiplier, PDE or domain module (blueprint import
acyclicity risk); its only dependency is Mathlib.
-/

namespace CylinderFourier.Internal.CountLp

open MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {E : Type*} [NormedAddCommGroup E]

/-! ## `count` has no null sets, and everything is measurable -/

omit [MeasurableSingletonClass ι] [Countable ι] [NormedAddCommGroup E] in
/-- For the counting measure, `a.e.` equality is genuine equality. -/
theorem eq_of_ae_eq_count {f g : ι → E} (h : f =ᵐ[(Measure.count : Measure ι)] g) : f = g := by
  rw [Filter.EventuallyEq, ae_iff] at h
  funext i
  by_contra hne
  have hmem : i ∈ {x : ι | ¬ f x = g x} := hne
  rw [Measure.count_eq_zero_iff.mp h] at hmem
  exact hmem.elim

/-- On a countable space with measurable singletons every function is strongly measurable. -/
theorem aestronglyMeasurable_count (f : ι → E) :
    AEStronglyMeasurable f (Measure.count : Measure ι) :=
  StronglyMeasurable.of_discrete.aestronglyMeasurable

/-! ## The two square-summability conditions -/

omit [Countable ι] in
private theorem lintegral_enorm_rpow_two_count (f : ι → E) :
    ∫⁻ i, ‖f i‖ₑ ^ (2 : ℝ) ∂(Measure.count : Measure ι)
      = ∑' i, ((‖f i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [lintegral_count]
  refine tsum_congr fun i => ?_
  rw [enorm_eq_nnnorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.coe_pow]

omit [Countable ι] in
/-- The `L²(count)`-seminorm as an `ℝ≥0∞`-valued square-summability expression. -/
theorem eLpNorm_two_count_eq (f : ι → E) :
    eLpNorm f 2 (Measure.count : Measure ι)
      = (∑' i, ((‖f i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) ^ ((2 : ℝ)⁻¹) := by
  classical
  by_cases hf : AEStronglyMeasurable f (Measure.count : Measure ι)
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
      show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, lintegral_enorm_rpow_two_count f, one_div]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    have hsum : (∑' i, ((‖f i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) = ∞ := by
      by_contra hsum
      apply hf
      have hs : (Function.support f).Countable := by
        simpa [Function.support] using Summable.countable_support_ennreal hsum
      letI : Countable (Function.support f) := hs.to_subtype
      have hrestrict : StronglyMeasurable (fun i : Function.support f => f i) :=
        StronglyMeasurable.of_discrete
      have hpiece := hrestrict.dite (g := fun _ => (0 : E)) stronglyMeasurable_const hs.measurableSet
      have heq : (fun i => if hi : i ∈ Function.support f then f (⟨i, hi⟩ : Function.support f)
          else 0) = f := by
        funext i
        by_cases hi : i ∈ Function.support f
        · simp [hi]
        · have hi0 : f i = 0 := by simpa [Function.support] using hi
          simp [hi, hi0]
      rw [heq] at hpiece
      exact hpiece.aestronglyMeasurable
    rw [hsum, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] in
/-- `Memℓp f 2`, in `ℝ≥0` square-summability form. -/
theorem memℓp_two_iff (f : ι → E) :
    Memℓp (E := fun _ : ι => E) f 2 ↔ Summable fun i => (‖f i‖₊ ^ 2 : ℝ≥0) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ← NNReal.summable_coe]
  refine summable_congr fun i => ?_
  push_cast
  rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **The two membership conditions agree.** `f` is square-integrable for the counting measure
exactly when it is square-summable. -/
theorem memLp_two_count_iff (f : ι → E) :
    MemLp f 2 (Measure.count : Measure ι) ↔ Memℓp (E := fun _ : ι => E) f 2 := by
  rw [memℓp_two_iff, memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  constructor
  · intro hlt
    rw [eLpNorm_two_count_eq] at hlt
    have hne : (∑' i, ((‖f i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact absurd hlt (lt_irrefl _)
    exact ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  · intro h
    rw [eLpNorm_two_count_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr h)

/-! ## The isometry -/

/-- The `L²(count)` class of a square-summable function. -/
noncomputable def toLpCount (f : lp (fun _ : ι => E) 2) :
    Lp E 2 (Measure.count : Measure ι) :=
  ((memLp_two_count_iff (f : ι → E)).mpr f.2).toLp (f : ι → E)

/-- `toLpCount` does not change the underlying function *at all* (not merely a.e.), because
`count` has no nonempty null set. -/
theorem coeFn_toLpCount (f : lp (fun _ : ι => E) 2) :
    ((toLpCount f : Lp E 2 (Measure.count : Measure ι)) : ι → E) = (f : ι → E) :=
  eq_of_ae_eq_count (MemLp.coeFn_toLp _)

theorem norm_toLpCount (f : lp (fun _ : ι => E) 2) : ‖toLpCount f‖ = ‖f‖ := by
  have hsum : Summable fun i => (‖(f : ι → E) i‖₊ ^ 2 : ℝ≥0) :=
    (memℓp_two_iff (f : ι → E)).mp f.2
  have hinside : (∑' i, ‖(f : ι → E) i‖ ^ ((2 : ℝ≥0∞).toReal))
      = ∑' i, ((‖(f : ι → E) i‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    refine tsum_congr fun i => ?_
    push_cast
    rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hL : ‖toLpCount f‖
      = (∑' i, ((‖(f : ι → E) i‖₊ ^ 2 : ℝ≥0) : ℝ)) ^ ((2 : ℝ)⁻¹) := by
    rw [Lp.norm_def, coeFn_toLpCount f, eLpNorm_two_count_eq,
      ← ENNReal.coe_tsum hsum, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, NNReal.coe_tsum]
  have hR : ‖f‖ = (∑' i, ((‖(f : ι → E) i‖₊ ^ 2 : ℝ≥0) : ℝ)) ^ ((2 : ℝ)⁻¹) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f, hinside]
    norm_num
  rw [hL, hR]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- `ℓ²(ι, E) → L²(count)` as a linear isometry. -/
noncomputable def toLpCountₗᵢ :
    lp (fun _ : ι => E) 2 →ₗᵢ[𝕜] Lp E 2 (Measure.count : Measure ι) where
  toFun := toLpCount
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (toLpCount f) (toLpCount g)] with i hi
    rw [hi, Pi.add_apply, coeFn_toLpCount, coeFn_toLpCount, coeFn_toLpCount]
    rfl
  map_smul' c f := by
    refine Lp.ext ?_
    simp only [RingHom.id_apply]
    filter_upwards [Lp.coeFn_smul c (toLpCount f)] with i hi
    rw [hi, Pi.smul_apply, coeFn_toLpCount, coeFn_toLpCount]
    rfl
  norm_map' := norm_toLpCount

theorem toLpCountₗᵢ_apply (f : lp (fun _ : ι => E) 2) :
    toLpCountₗᵢ (𝕜 := 𝕜) f = toLpCount f := rfl

theorem surjective_toLpCountₗᵢ :
    Function.Surjective (toLpCountₗᵢ (ι := ι) (𝕜 := 𝕜) (E := E)) := by
  intro F
  have hmem : Memℓp (E := fun _ : ι => E) (F : ι → E) 2 :=
    (memLp_two_count_iff _).mp (Lp.memLp F)
  refine ⟨⟨(F : ι → E), hmem⟩, ?_⟩
  rw [toLpCountₗᵢ_apply]
  refine Lp.ext ?_
  rw [coeFn_toLpCount]

/-- **The `count`/`ℓ²` bridge.** For a countable index type with measurable singletons, the
discrete little-`ℓ²` space and the measure-theoretic `L²` space of the counting measure are
isometrically isomorphic, by the identity on underlying functions.  (Mathlib TODO, absent at
`v4.29.1`.) -/
noncomputable def countLpₗᵢ :
    lp (fun _ : ι => E) 2 ≃ₗᵢ[𝕜] Lp E 2 (Measure.count : Measure ι) :=
  LinearIsometryEquiv.ofSurjective toLpCountₗᵢ surjective_toLpCountₗᵢ

theorem countLpₗᵢ_apply (f : lp (fun _ : ι => E) 2) :
    countLpₗᵢ (𝕜 := 𝕜) f = toLpCount f := rfl

@[simp]
theorem countLpₗᵢ_apply_apply (f : lp (fun _ : ι => E) 2) (i : ι) :
    ((countLpₗᵢ (𝕜 := 𝕜) f : Lp E 2 (Measure.count : Measure ι)) : ι → E) i
      = (f : ι → E) i := by
  rw [countLpₗᵢ_apply, coeFn_toLpCount]

@[simp]
theorem countLpₗᵢ_symm_apply_apply (F : Lp E 2 (Measure.count : Measure ι)) (i : ι) :
    (((countLpₗᵢ (𝕜 := 𝕜) (E := E)).symm F : lp (fun _ : ι => E) 2) : ι → E) i
      = (F : ι → E) i := by
  have h := countLpₗᵢ_apply_apply (𝕜 := 𝕜) ((countLpₗᵢ (𝕜 := 𝕜) (E := E)).symm F) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

theorem norm_countLpₗᵢ (f : lp (fun _ : ι => E) 2) : ‖countLpₗᵢ (𝕜 := 𝕜) f‖ = ‖f‖ :=
  (countLpₗᵢ (𝕜 := 𝕜)).norm_map f

end CylinderFourier.Internal.CountLp
