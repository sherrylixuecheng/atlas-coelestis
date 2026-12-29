import Coelestis.Plasma.WoltjerBiotSavartKernel
import Coelestis.Plasma.WoltjerContinuousIntegral

/-!
# PL-12 · Bounded-domain Biot–Savart on (L^2)

Restrict volume to a measurable subset of a radius-(R) ball.
Any two points in the domain have separation less than (2R).
The exact inverse-square ball mass controls both rows and columns, so
the vector Schur bound realizes the Biot–Savart integral as a bounded
operator on this (L^2) space. The integrands are Bochner integrable
for almost every observation point.

Reference: Cantarella, DeTurck and Gluck, J. Math. Phys. 42, 876–905 (2001),
§VII, doi:10.1063/1.1329659. Catalogue parent: PL-12.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Coelestis.Electromagnetism Filter Matrix MeasureTheory Metric Set Space
open scoped ENNReal NNReal RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Vector" => (EuclideanSpace ℝ (Fin 3))
local notation "L2On[" Ω "]" => (Lp Vector 2 (volume.restrict Ω))

/-- The Biot–Savart kernel with the denominator radius clamped below by `r`. -/
noncomputable def woltjerBiotSavartCutoff (r : ℝ) (z : Point) (v : Vector) : Vector :=
  ((1 / (4 * Real.pi)) * ((max r ‖z‖) ^ 3)⁻¹) • WithLp.toLp 2 (v.ofLp ⨯₃ z.val)

private noncomputable def crossDisplacement : Point →L[ℝ] Vector →L[ℝ] Vector :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let C (z : Point) : Vector →L[ℝ] Vector :=
    (e.symm.toLinearMap.comp ((crossProduct.flip z.val).comp e.toLinearMap)).toContinuousLinearMap
  (show Point →ₗ[ℝ] Vector →L[ℝ] Vector from {
    toFun := C
    map_add' := fun x y => ContinuousLinearMap.ext fun v => by
      change WithLp.toLp 2 (v.ofLp ⨯₃ (x + y).val) =
        WithLp.toLp 2 (v.ofLp ⨯₃ x.val) + WithLp.toLp 2 (v.ofLp ⨯₃ y.val)
      rw [Space.add_val, (crossProduct v.ofLp).map_add] <;> rfl
    map_smul' := fun t x => ContinuousLinearMap.ext fun v => by
      change WithLp.toLp 2 (v.ofLp ⨯₃ (t • x).val) = t • WithLp.toLp 2 (v.ofLp ⨯₃ x.val)
      rw [Space.smul_val, show (fun i => t * x.val i) = t • x.val from rfl,
        (crossProduct v.ofLp).map_smul] <;> rfl }).toContinuousLinearMap

private noncomputable def linearKernel (z : Point) : Vector →L[ℝ] Vector :=
  ((1 / (4 * Real.pi)) * (‖z‖ ^ 3)⁻¹) • crossDisplacement z

private theorem linearKernel_apply (z : Point) (v : Vector) :
    linearKernel z v = biotSavartKernel 1 v z := rfl

private noncomputable def majorant (z : Point) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (4 * Real.pi)) * (‖z‖ ^ 2)⁻¹)

private theorem majorant_bound (z : Point) (v : Vector) :
    ‖linearKernel z v‖ₑ ≤ majorant z * ‖v‖ₑ := by
  rw [linearKernel_apply, majorant, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_assoc, mul_comm ‖v‖] using woltjer_biotSavart_kernel_norm_le v z

private theorem majorant_measurable : Measurable majorant :=
  (measurable_const.mul ((continuous_norm.pow 2).measurable.inv)).ennreal_ofReal

private theorem linearKernel_stronglyMeasurable : StronglyMeasurable linearKernel :=
  (measurable_const.mul ((continuous_norm.pow 3).measurable.inv)).stronglyMeasurable.smul
    crossDisplacement.continuous.stronglyMeasurable

private theorem field_eq_integral {Ω : Set Point} {x : Point} {f : Point → Vector}
    (hInt : IntegrableOn (fun y => biotSavartKernel 1 (f y) (x - y)) Ω) :
    biotSavartField 1 Ω f x = ∫ y in Ω, biotSavartKernel 1 (f y) (x - y) := by
  ext i
  let coord : Vector →L[ℝ] ℝ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  change (∫ y in Ω, biotSavartKernel 1 (f y) (x - y) i) =
    coord (∫ y in Ω, biotSavartKernel 1 (f y) (x - y))
  exact coord.integral_comp_comm hInt

private theorem majorant_row {Ω : Set Point} {x : Point} {r : ℝ} (hr : 0 ≤ r)
    (hSub : Ω ⊆ ball x r) :
    (∫⁻ y in Ω, majorant (x - y)) ≤ ENNReal.ofReal r := by
  obtain ⟨hInt, hMass⟩ := woltjer_biotSavart_cutoff_mass x r hr Ω
  rw [inter_eq_left.mpr hSub] at hInt hMass
  unfold majorant
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun y => by positivity)]
  exact ENNReal.ofReal_le_ofReal hMass

/-- The unit-permeability Biot–Savart integral defines a bounded (L^2)
operator on any measurable subset of a bounded ball. -/
theorem woltjer_biotSavart_bounded_l2 (Ω : Set Point) (hΩ : MeasurableSet Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R) :
    ∃ T : L2On[Ω] →L[ℝ] L2On[Ω], ‖T‖ ≤ 2 * (R : ℝ) ∧
      ∀ f : L2On[Ω], (∀ᵐ x ∂volume.restrict Ω,
          IntegrableOn (fun y => Coelestis.Electromagnetism.biotSavartKernel 1 (f y) (x - y)) Ω) ∧
        (T f : Point → Vector) =ᵐ[volume.restrict Ω] fun x =>
          Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Point → Vector) x := by
  let K (p : Point × Point) := linearKernel (p.1 - p.2)
  let w (p : Point × Point) := majorant (p.1 - p.2)
  have hDisp : Continuous (fun p : Point × Point => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hK : StronglyMeasurable K := linearKernel_stronglyMeasurable.comp_measurable hDisp.measurable
  have hCover (x : Point) (hx : x ∈ Ω) : Ω ⊆ ball x (2 * (R : ℝ)) := by
    intro y hy
    have hxR := mem_ball_zero_iff.mp (hSub hx)
    have hyR := mem_ball_zero_iff.mp (hSub hy)
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le y x).trans_lt (by linarith)
  let M : ℝ≥0 := 2 * R
  have hM : ENNReal.ofReal (2 * (R : ℝ)) = (M : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  have hRow : ∀ᵐ x ∂volume.restrict Ω, (∫⁻ y in Ω, w (x, y)) ≤ M := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [← hM]
    exact majorant_row (by positivity) (hCover x hx)
  have hCol : ∀ᵐ y ∂volume.restrict Ω, (∫⁻ x in Ω, w (x, y)) ≤ M := by
    filter_upwards [ae_restrict_mem hΩ] with y hy
    rw [← hM]
    calc
      _ = ∫⁻ x in Ω, majorant (y - x) := by
        apply lintegral_congr
        intro x
        change majorant (x - y) = majorant (y - x)
        simp only [majorant, norm_sub_rev x y]
      _ ≤ _ := majorant_row (by positivity) (hCover y hy)
  obtain ⟨T, hT, hAction⟩ :=
    woltjer_schur_integral_operator (volume.restrict Ω) K hK w
      (majorant_measurable.comp hDisp.measurable) M
      (fun p v => majorant_bound (p.1 - p.2) v) hRow hCol
  refine ⟨T, by simpa [M] using hT, fun f => ?_⟩
  have hInt : ∀ᵐ x ∂volume.restrict Ω,
      IntegrableOn (fun y => biotSavartKernel 1 (f y) (x - y)) Ω := by
    simpa only [IntegrableOn, K, linearKernel_apply] using (hAction f).1
  refine ⟨hInt, ?_⟩
  filter_upwards [(hAction f).2, hInt] with x hx hix
  simpa only [K, linearKernel_apply, field_eq_integral hix] using hx

private noncomputable def cutoffLinear (r : ℝ) (z : Point) : Vector →L[ℝ] Vector :=
  ((1 / (4 * Real.pi)) * ((max r ‖z‖) ^ 3)⁻¹) • crossDisplacement z

private theorem cutoffLinear_apply (r : ℝ) (z : Point) (v : Vector) :
    cutoffLinear r z v = woltjerBiotSavartCutoff r z v := rfl

private theorem cutoffLinear_continuous {r : ℝ} (hr : 0 < r) : Continuous (cutoffLinear r) :=
  (continuous_const.mul (((continuous_const.max continuous_norm).pow 3).inv₀ fun z =>
    pow_ne_zero _ (hr.trans_le (le_max_left r ‖z‖)).ne')).smul crossDisplacement.continuous

private theorem cutoffLinear_reciprocity (r : ℝ) (z : Point) (u v : Vector) :
    ⟪cutoffLinear r z u, v⟫ = ⟪u, cutoffLinear r (-z) v⟫ := by
  simp only [cutoffLinear_apply, woltjerBiotSavartCutoff, norm_neg,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply] <;> ring

private theorem cutoff_difference_bound {r : ℝ} (hr : 0 < r) (z : Point) (v : Vector) :
    ‖(linearKernel z - cutoffLinear r z) v‖ₑ ≤
      (if ‖z‖ < r then majorant z else 0) * ‖v‖ₑ := by
  by_cases hNear : ‖z‖ < r
  · rw [if_pos hNear]
    refine le_trans ?_ (majorant_bound z v)
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : z = 0
    · simp [hz, cutoffLinear, linearKernel]
    have hPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let a : ℝ := (1 / (4 * Real.pi)) * (‖z‖ ^ 3)⁻¹
    let b : ℝ := (1 / (4 * Real.pi)) * (r ^ 3)⁻¹
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hle : b ≤ a := by
      dsimp [a, b]
      exact mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (pow_pos hr 3) (pow_pos hPos 3)).2
          (pow_le_pow_left₀ hPos.le hNear.le 3)) (by positivity)
    rw [ContinuousLinearMap.sub_apply]
    change ‖a • crossDisplacement z v -
      ((1 / (4 * Real.pi)) * ((max r ‖z‖) ^ 3)⁻¹) • crossDisplacement z v‖ ≤
        ‖a • crossDisplacement z v‖
    rw [max_eq_left hNear.le]
    change ‖a • crossDisplacement z v - b • crossDisplacement z v‖ ≤ ‖a • crossDisplacement z v‖
    rw [← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle), Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hb) (norm_nonneg _)
  · rw [if_neg hNear]
    simp [linearKernel, cutoffLinear, max_eq_right (not_lt.mp hNear)]

private theorem cutoff_majorant_row (Ω : Set Point) (x : Point) (r : ℝ≥0) :
    (∫⁻ y in Ω, if ‖x - y‖ < (r : ℝ) then majorant (x - y) else 0) ≤ (r : ℝ≥0∞) := by
  have hIndicator (y : Point) :
      (if ‖x - y‖ < (r : ℝ) then majorant (x - y) else 0) =
        (ball x (r : ℝ)).indicator (fun y => majorant (x - y)) y := by
    simp [Set.indicator, mem_ball, dist_eq_norm, norm_sub_rev y x]
  simp_rw [hIndicator]
  rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball, inter_comm]
  obtain ⟨hInt, hMass⟩ := woltjer_biotSavart_cutoff_mass x r r.coe_nonneg Ω
  unfold majorant
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun y => by positivity),
    ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hMass

/-- Clamping the denominator below a positive radius costs at most that
radius in operator norm. -/
theorem woltjer_biotSavart_cutoff_operator_norm (Ω : Set Point)
    (T : L2On[Ω] →L[ℝ] L2On[Ω])
    (hRealizes : ∀ f : L2On[Ω], (∀ᵐ x ∂volume.restrict Ω,
        IntegrableOn (fun y => Coelestis.Electromagnetism.biotSavartKernel 1 (f y) (x - y)) Ω) ∧
      (T f : Point → Vector) =ᵐ[volume.restrict Ω] fun x =>
        Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Point → Vector) x)
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ C : L2On[Ω] →L[ℝ] L2On[Ω], ‖T - C‖ ≤ (r : ℝ) ∧
      ∀ f : L2On[Ω], (C f : Point → Vector) =ᵐ[volume.restrict Ω]
        fun x => ∫ y in Ω, woltjerBiotSavartCutoff r (x - y) (f y) := by
  let K (p : Point × Point) := linearKernel (p.1 - p.2) - cutoffLinear r (p.1 - p.2)
  let w (p : Point × Point) :=
    if ‖p.1 - p.2‖ < (r : ℝ) then majorant (p.1 - p.2) else 0
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hDisp : Continuous (fun p : Point × Point => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hK : StronglyMeasurable K :=
    (linearKernel_stronglyMeasurable.comp_measurable hDisp.measurable).sub
      ((cutoffLinear_continuous hrReal).comp hDisp).stronglyMeasurable
  have hw : Measurable w :=
    Measurable.ite (measurableSet_lt hDisp.norm.measurable measurable_const)
      (majorant_measurable.comp hDisp.measurable) measurable_const
  have hRow : ∀ᵐ x ∂volume.restrict Ω, (∫⁻ y in Ω, w (x, y)) ≤ (r : ℝ≥0∞) :=
    Eventually.of_forall fun x => cutoff_majorant_row Ω x r
  have hCol : ∀ᵐ y ∂volume.restrict Ω, (∫⁻ x in Ω, w (x, y)) ≤ (r : ℝ≥0∞) := by
    filter_upwards [] with y
    calc
      _ = ∫⁻ x in Ω, w (y, x) := by
        apply lintegral_congr
        intro x
        simp only [w, norm_sub_rev x y, majorant]
      _ ≤ _ := cutoff_majorant_row Ω y r
  obtain ⟨D, hD, hAction⟩ := woltjer_schur_integral_operator (volume.restrict Ω)
    K hK w hw r (fun p v => cutoff_difference_bound hrReal (p.1 - p.2) v) hRow hCol
  refine ⟨T - D, by simpa only [sub_sub_cancel] using hD, fun f => ?_⟩
  have hRowD : ∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun y =>
      biotSavartKernel 1 (f y) (x - y) - woltjerBiotSavartCutoff r (x - y) (f y)) Ω := by
    simpa only [IntegrableOn, K, ContinuousLinearMap.sub_apply, linearKernel_apply, cutoffLinear_apply]
      using (hAction f).1
  filter_upwards [Lp.coeFn_sub (T f) (D f), (hRealizes f).1, (hRealizes f).2,
    hRowD, (hAction f).2] with x hx hTi hTpair hDi hDpair
  change ((T f - D f : L2On[Ω]) : Point → Vector) x =
    ∫ y in Ω, woltjerBiotSavartCutoff r (x - y) (f y)
  rw [hx, Pi.sub_apply, hTpair, hDpair, field_eq_integral hTi]
  simp only [K, ContinuousLinearMap.sub_apply, linearKernel_apply, cutoffLinear_apply]
  rw [← integral_sub hTi hDi]
  simp only [sub_sub_cancel]

/-- The bounded-domain Biot–Savart operator is compact and symmetric, as an
operator-norm limit of continuous reciprocal cutoff operators. -/
theorem woltjer_biotSavart_compact_l2 (Ω : Set Point) (hΩ : MeasurableSet Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R) :
    ∃ T : L2On[Ω] →L[ℝ] L2On[Ω], IsCompactOperator T ∧
      (∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) ∧ ‖T‖ ≤ 2 * (R : ℝ) ∧
      ∀ f : L2On[Ω], (∀ᵐ x ∂volume.restrict Ω,
          IntegrableOn (fun y => Coelestis.Electromagnetism.biotSavartKernel 1 (f y) (x - y)) Ω) ∧
        (T f : Point → Vector) =ᵐ[volume.restrict Ω] fun x =>
          Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Point → Vector) x := by
  let S := closedBall (0 : Point) (R : ℝ)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hΩS : Ω ⊆ S := hSub.trans ball_subset_closedBall
  let μ := (volume : Measure Point).restrict Ω
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict Ω) univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono hΩS).trans_lt hS.measure_lt_top⟩
  have hMass : ∀ᵐ x ∂μ, x ∈ S := (ae_restrict_mem hΩ).mono fun _ hx => hΩS hx
  obtain ⟨T, hNorm, hRealizes⟩ := woltjer_biotSavart_bounded_l2 Ω hΩ R hSub
  let symmetric : Set (L2On[Ω] →L[ℝ] L2On[Ω]) := {C | ∀ f g, ⟪C f, g⟫ = ⟪f, C g⟫}
  let CSet : Set (L2On[Ω] →L[ℝ] L2On[Ω]) := {C | IsCompactOperator C} ∩ symmetric
  have hSymClosed : IsClosed symmetric := by
    have hTest (f g : L2On[Ω]) :
        IsClosed {C : L2On[Ω] →L[ℝ] L2On[Ω] | ⟪C f, g⟫ = ⟪f, C g⟫} := by
      have hf : Continuous (fun C : L2On[Ω] →L[ℝ] L2On[Ω] => C f) := continuous_eval_const f
      have hg : Continuous (fun C : L2On[Ω] →L[ℝ] L2On[Ω] => C g) := continuous_eval_const g
      exact isClosed_eq (hf.inner continuous_const) (continuous_const.inner hg)
    convert isClosed_iInter (fun f => isClosed_iInter (hTest f)) using 1
    ext C
    simp [symmetric]
  have hClosed : IsClosed CSet := isClosed_setOfPred_isCompactOperator.inter hSymClosed
  have hLimit : T ∈ CSet := by
    apply hClosed.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r := (ε / 2).toNNReal
    have hrCo : (r : ℝ) = ε / 2 := Real.coe_toNNReal _ (by positivity)
    have hrReal : 0 < (r : ℝ) := by rw [hrCo]; positivity
    have hr : 0 < r := by exact_mod_cast hrReal
    obtain ⟨C, hCerror, hCRealizes⟩ := woltjer_biotSavart_cutoff_operator_norm Ω T hRealizes r hr
    let K (p : Point × Point) := cutoffLinear r (p.1 - p.2)
    have hKernel : Continuous K :=
      (cutoffLinear_continuous hrReal).comp (continuous_fst.sub continuous_snd)
    have hRep (f : L2On[Ω]) : (C f : Point → Vector) =ᵐ[μ]
        fun x => ∫ y, K (x, y) (f y) ∂μ := by
      simpa only [K, cutoffLinear_apply, μ] using hCRealizes f
    have hRecip (x y : Point) (u v : Vector) : ⟪K (x, y) u, v⟫ = ⟪u, K (y, x) v⟫ := by
      simpa only [K, neg_sub] using cutoffLinear_reciprocity r (x - y) u v
    have hC := woltjer_continuous_integral_operator_compact μ S hS hMass K hKernel C hRep
    have hCSym :=
      woltjer_continuous_integral_operator_symmetric μ S hS hMass K hKernel hRecip C hRep
    refine ⟨C, ⟨hC, hCSym⟩, ?_⟩
    rw [_root_.dist_eq_norm]
    exact hCerror.trans_lt (by rw [hrCo]; linarith)
  exact ⟨T, hLimit.1, hLimit.2, hNorm, hRealizes⟩

end Coelestis.Plasma
