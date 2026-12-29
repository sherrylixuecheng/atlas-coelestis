import Coelestis.Electromagnetism.BiotSavartStokes
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EL-17 · Biot–Savart inside the source region

On Euclidean three-space, a C¹ volume current vanishing outside a compact set
has a Biot–Savart integral equal to the curl of its Newton vector potential
at every point. For a C² divergence-free current this gives the differential
Maxwell equations for the integral field and Ampère's circulation law for a
C² parametrized square, including when its boundary meets the source.

The derivative is transferred to the current by convolution calculus. Smooth
regularization of the Newton kernel, integration by parts and dominated
convergence then transfer it back to the kernel. Its derivative is bounded by
the locally integrable inverse square of the distance. These results concern
volume currents, with Ampère circulation stated for one parametrized square.

Catalogue id: EL-17.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space Matrix MeasureTheory Filter Coelestis.Shared
open scoped InnerProductSpace Convolution Interval Topology

private noncomputable def inverseNormPower (k : ℕ) (z : Space 3) : ℝ := (‖z‖ ^ k)⁻¹

private theorem inverseNormPower_locallyIntegrable (k : ℕ) (hk : k < 3) :
    LocallyIntegrable (inverseNormPower k) (volume : Measure (Space 3)) := by
  have hd : Module.finrank ℝ (Space 3) = 3 := Space.finrank_eq_dim
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := k) ?_ ?_ ?_ ?_
  · rw [hd]; norm_num
  · rw [hd]; exact_mod_cast hk
  · filter_upwards with z
    simp [inverseNormPower, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
  · exact ((continuous_norm.pow k).measurable.inv).aestronglyMeasurable

private theorem integrable_mul_inverseNormPower {u : Space 3 → ℝ} (hu : Continuous u)
    (hcu : HasCompactSupport u) (x : Space 3) (k : ℕ) (hk : k < 3) :
    Integrable (fun y => u y * inverseNormPower k (x - y)) := by
  have hex := hcu.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hu
    (inverseNormPower_locallyIntegrable k hk) x
  simpa [ConvolutionExistsAt] using hex

private noncomputable def regularRadius (x : Space 3) (ε : ℝ) (y : Space 3) : ℝ :=
  Real.sqrt (‖x - y‖ ^ 2 + ε)

private theorem regularRadius_pos (x y : Space 3) {ε : ℝ} (hε : 0 < ε) :
    0 < regularRadius x ε y :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)

private theorem continuous_regularRadius (x : Space 3) (ε : ℝ) :
    Continuous (regularRadius x ε) :=
  Real.continuous_sqrt.comp (((continuous_const.sub continuous_id).norm.pow 2).add continuous_const)

private theorem norm_le_regularRadius (x y : Space 3) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖x - y‖ ≤ regularRadius x ε y := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x - y))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)

private theorem regularRadius_tendsto (x y : Space 3) :
    Tendsto (fun n : ℕ => regularRadius x (1 / ((n : ℝ) + 1)) y) atTop (𝓝 ‖x - y‖) := by
  have h := (tendsto_const_nhds (x := ‖x - y‖ ^ 2)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [Function.comp_def, regularRadius, Real.sqrt_sq, norm_nonneg] using
    (Real.continuous_sqrt.tendsto (‖x - y‖ ^ 2 + 0)).comp h

private noncomputable def kernelSlope (x : Space 3) (ε : ℝ) (j : Fin 3) (y : Space 3) : ℝ :=
  (regularRadius x ε y ^ 3)⁻¹ * (x - y) j

private theorem kernelSlope_zero (x y : Space 3) (j : Fin 3) :
    kernelSlope x 0 j y = inverseNormPower 3 (x - y) * (x - y) j := by
  simp [kernelSlope, regularRadius, inverseNormPower, Real.sqrt_sq, norm_nonneg]

private theorem kernelSlope_bound (x y : Space 3) (j : Fin 3) (hy : y ≠ x)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖kernelSlope x ε j y‖ ≤ inverseNormPower 2 (x - y) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have hle := norm_le_regularRadius x y hε
  have hR := hr.trans_le hle
  have hc : ‖(x - y) j‖ ≤ ‖x - y‖ := by
    rw [Space.apply_eq_basis_repr_apply, ← Space.basis.repr.norm_map (x - y)]
    exact PiLp.norm_apply_le _ _
  rw [kernelSlope, norm_mul, norm_inv, Real.norm_eq_abs (regularRadius x ε y ^ 3),
    abs_of_pos (pow_pos hR 3)]
  calc
    (regularRadius x ε y ^ 3)⁻¹ * ‖(x - y) j‖
        ≤ (‖x - y‖ ^ 3)⁻¹ * ‖x - y‖ :=
      mul_le_mul ((inv_le_inv₀ (by positivity) (by positivity)).2
        (pow_le_pow_left₀ hr.le hle 3)) hc (norm_nonneg _) (by positivity)
    _ = inverseNormPower 2 (x - y) := by
      unfold inverseNormPower
      field_simp

private theorem regularKernel_deriv (x y : Space 3) (j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (fun z => (regularRadius x ε z)⁻¹) y (basis j) = kernelSlope x ε j y := by
  have harg : 0 < ‖x - y‖ ^ 2 + ε := by positivity
  have hs := (((hasFDerivAt_id y).const_sub x).norm_sq.add_const ε).sqrt harg.ne'
  have hi := (hasFDerivAt_inv (regularRadius_pos x y hε).ne').comp y hs
  change HasFDerivAt (fun z => (regularRadius x ε z)⁻¹) _ y at hi
  rw [hi.fderiv]
  simp only [kernelSlope, regularRadius, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, _root_.smul_apply, smul_eq_mul,
    _root_.neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_neg_right, Space.inner_basis]
  have hr : Real.sqrt (‖x - y‖ ^ 2 + ε) ≠ 0 := (regularRadius_pos x y hε).ne'
  field_simp
  ring

private theorem integrable_mul_kernelSlope {u : Space 3 → ℝ} (hu : Continuous u)
    (hcu : HasCompactSupport u) (x : Space 3) (j : Fin 3) :
    Integrable (fun y => u y * kernelSlope x 0 j y) := by
  have hb := integrable_mul_inverseNormPower hu.norm
    (hcu.comp_left (g := norm) (by simp)) x 2 (by decide)
  refine hb.mono' ?_ ?_
  · have hm : Measurable (fun y => kernelSlope x 0 j y) := by
      unfold kernelSlope
      exact (((continuous_regularRadius x 0).pow 3).measurable.inv).mul (by fun_prop)
    exact (hu.measurable.mul hm).aestronglyMeasurable
  · filter_upwards [(volume : Measure (Space 3)).ae_ne x] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (kernelSlope_bound x y j hy le_rfl) (norm_nonneg _)

private theorem integral_currentDeriv_mul_newton {f : Space 3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (x : Space 3) (j : Fin 3) :
    (∫ y, fderiv ℝ f y (basis j) * inverseNormPower 1 (x - y)) =
      -(∫ y, f y * kernelSlope x 0 j y) := by
  let d : Space 3 → ℝ := fun y => fderiv ℝ f y (basis j)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hd : Continuous d := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcd : HasCompactSupport d :=
    (hcf.fderiv ℝ).comp_left (g := fun L : Space 3 →L[ℝ] ℝ => L (basis j)) (by simp)
  have hKr (n : ℕ) : Continuous (fun y => (regularRadius x (ε n) y)⁻¹) :=
    (continuous_regularRadius x (ε n)).inv₀ fun y => (regularRadius_pos x y (hε n)).ne'
  have hSr (n : ℕ) : Continuous (kernelSlope x (ε n) j) := by
    unfold kernelSlope
    exact (((continuous_regularRadius x (ε n)).pow 3).inv₀
      fun y => pow_ne_zero 3 (regularRadius_pos x y (hε n)).ne').mul (by fun_prop)
  have hL : Tendsto (fun n => ∫ y, d y * (regularRadius x (ε n) y)⁻¹) atTop
      (𝓝 (∫ y, d y * inverseNormPower 1 (x - y))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖d y‖ * inverseNormPower 1 (x - y)) (fun n => (hd.mul (hKr n)).aestronglyMeasurable)
      (integrable_mul_inverseNormPower hd.norm (hcd.comp_left (g := norm) (by simp))
        x 1 (by decide)) ?_ ?_
    · intro n
      filter_upwards [(volume : Measure (Space 3)).ae_ne x] with y hy
      have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      rw [norm_mul, norm_inv, Real.norm_eq_abs (regularRadius x (ε n) y),
        abs_of_pos (regularRadius_pos x y (hε n)), inverseNormPower, pow_one]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (regularRadius_pos x y (hε n)) hp).2
        (norm_le_regularRadius x y (hε n).le)) (norm_nonneg _)
    · filter_upwards [(volume : Measure (Space 3)).ae_ne x] with y hy
      have hp : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)
      simpa only [inverseNormPower, pow_one] using
        tendsto_const_nhds.mul ((regularRadius_tendsto x y).inv₀ hp)
  have hR : Tendsto (fun n => ∫ y, f y * kernelSlope x (ε n) j y) atTop
      (𝓝 (∫ y, f y * kernelSlope x 0 j y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖f y‖ * inverseNormPower 2 (x - y))
      (fun n => (hf.continuous.mul (hSr n)).aestronglyMeasurable)
      (integrable_mul_inverseNormPower hf.continuous.norm (hcf.comp_left (g := norm) (by simp))
        x 2 (by decide)) ?_ ?_
    · intro n
      filter_upwards [(volume : Measure (Space 3)).ae_ne x] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (kernelSlope_bound x y j hy (hε n).le) (norm_nonneg _)
    · filter_upwards [(volume : Measure (Space 3)).ae_ne x] with y hy
      have hp : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)
      rw [kernelSlope_zero]
      exact tendsto_const_nhds.mul
        ((((regularRadius_tendsto x y).pow 3).inv₀ (pow_ne_zero 3 hp)).mul tendsto_const_nhds)
  have hIBP (n : ℕ) : (∫ y, d y * (regularRadius x (ε n) y)⁻¹) =
      -(∫ y, f y * kernelSlope x (ε n) j y) := by
    have hdiff (y : Space 3) : DifferentiableAt ℝ (fun z => (regularRadius x (ε n) z)⁻¹) y := by
      have hp : 0 < ‖x - y‖ ^ 2 + ε n := add_pos_of_nonneg_of_pos (sq_nonneg _) (hε n)
      have hs := (((hasFDerivAt_id y).const_sub x).norm_sq.add_const (ε n)).sqrt hp.ne'
      exact ((hasFDerivAt_inv (regularRadius_pos x y (hε n)).ne').comp y hs).differentiableAt
    have hleft : Integrable (fun y => fderiv ℝ f y (basis j) * (regularRadius x (ε n) y)⁻¹) :=
      (hd.mul (hKr n)).integrable_of_hasCompactSupport hcd.mul_right
    have hright : Integrable (fun y => f y * fderiv ℝ
        (fun z => (regularRadius x (ε n) z)⁻¹) y (basis j)) := by
      simp_rw [regularKernel_deriv x _ j (hε n)]
      exact (hf.continuous.mul (hSr n)).integrable_of_hasCompactSupport hcf.mul_right
    have hproduct : Integrable (fun y => f y * (regularRadius x (ε n) y)⁻¹) :=
      (hf.continuous.mul (hKr n)).integrable_of_hasCompactSupport hcf.mul_right
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hleft hright hproduct
      (fun y _ => hf.differentiable one_ne_zero y) (fun y _ => hdiff y)
    simp_rw [regularKernel_deriv x _ j (hε n)] at h
    change (∫ y, f y * kernelSlope x (ε n) j y) =
      -(∫ y, d y * (regularRadius x (ε n) y)⁻¹) at h
    rw [h, neg_neg]
  have hR' := (continuous_neg.tendsto _).comp hR
  have heq : (fun n => ∫ y, d y * (regularRadius x (ε n) y)⁻¹) =
      fun n => -(∫ y, f y * kernelSlope x (ε n) j y) := funext hIBP
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR'

private noncomputable def currentNewtonConv (f : Space 3 → ℝ) : Space 3 → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] inverseNormPower 1

private theorem currentNewtonConv_deriv {f : Space 3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (x : Space 3) (j : Fin 3) :
    fderiv ℝ (currentNewtonConv f) x (basis j) =
      -(∫ y, f y * kernelSlope x 0 j y) := by
  have hLoc := inverseNormPower_locallyIntegrable 1 (by decide)
  have h := hcf.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hLoc x
  have hex : ConvolutionExistsAt (fderiv ℝ f) (inverseNormPower 1) x
      ((ContinuousLinearMap.mul ℝ ℝ).precompL (Space 3)) volume :=
    (hcf.fderiv ℝ).convolutionExists_left _ (hf.continuous_fderiv one_ne_zero) hLoc x
  rw [currentNewtonConv, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  exact integral_currentDeriv_mul_newton hf hcf x j

private theorem potential_deriv_everywhere (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 1 J)
    (hSupp : ∀ x ∉ K, J x = 0) (x : Space 3) (i j : Fin 3) :
    ∂[j] (fun z => magnetostaticPotential μ₀ K J z i) x =
      ∫ y in K, ((μ₀ / (4 * Real.pi)) * (-(‖x - y‖ ^ 3)⁻¹)) * (x - y) j * J y i := by
  let f : Space 3 → ℝ := fun y => J y i
  let c : ℝ := μ₀ / (4 * Real.pi)
  have hf : ContDiff ℝ 1 f := contDiff_euclidean.1 hJ i
  have hcf : HasCompactSupport f :=
    HasCompactSupport.intro hK fun y hy => by simp [f, hSupp y hy]
  have hfun : (fun z => magnetostaticPotential μ₀ K J z i) = fun z => c * currentNewtonConv f z := by
    funext z
    simp only [magnetostaticPotential, PiLp.toLp_apply, currentNewtonConv, convolution_def,
      ContinuousLinearMap.mul_apply', ← integral_const_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hSupp y hy])]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [c, f, inverseNormPower, pow_one]
      ring)
  have hdiff : DifferentiableAt ℝ (currentNewtonConv f) x :=
    (hcf.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf
      (inverseNormPower_locallyIntegrable 1 (by decide)) x).differentiableAt
  change fderiv ℝ (fun z => magnetostaticPotential μ₀ K J z i) x (basis j) = _
  rw [hfun, fderiv_const_mul hdiff]
  change c * fderiv ℝ (currentNewtonConv f) x (basis j) = _
  rw [currentNewtonConv_deriv hf hcf, mul_neg, ← integral_const_mul, ← integral_neg,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hSupp y hy])]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simp only [kernelSlope_zero, inverseNormPower, c, f]
    ring)

/-- The Newton potential's curl is the Biot–Savart integral at every point for
a C¹ volume current vanishing outside the compact source region. -/
theorem curl_magnetostaticPotential_eq_biotSavart_everywhere (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 1 J)
    (hJ_support : ∀ x ∉ K, J x = 0) :
    (∇ ⨯ magnetostaticPotential μ₀ K J) = biotSavartField μ₀ K J := by
  funext x
  ext i
  change ∂[i + 1] (fun z => magnetostaticPotential μ₀ K J z (i + 2)) x -
    ∂[i + 2] (fun z => magnetostaticPotential μ₀ K J z (i + 1)) x = _
  rw [potential_deriv_everywhere μ₀ hK hJ hJ_support, potential_deriv_everywhere μ₀ hK hJ hJ_support]
  have hInt (j k : Fin 3) : IntegrableOn (fun y =>
      ((μ₀ / (4 * Real.pi)) * (-(‖x - y‖ ^ 3)⁻¹)) * (x - y) j * J y k) K := by
    have hi := integrable_mul_kernelSlope (contDiff_euclidean.1 hJ k).continuous
      (HasCompactSupport.intro hK fun y hy => by simp [hJ_support y hy]) x j
    refine ((hi.const_mul (-(μ₀ / (4 * Real.pi)))).congr ?_).integrableOn
    exact Filter.Eventually.of_forall fun y => by simp only [kernelSlope_zero, inverseNormPower]; ring
  rw [← integral_sub (hInt _ _) (hInt _ _)]
  change (∫ y in K, _) = ∫ y in K, _
  apply integral_congr_ae
  filter_upwards with y
  fin_cases i <;> simp [biotSavartKernel, cross_apply, Matrix.cons_val] <;> ring

/-- The Biot–Savart integral field of a C² steady current obeys both
differential magnetostatic Maxwell equations everywhere. -/
theorem biotSavart_maxwell_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0) :
    (∇ ⬝ biotSavartField μ₀ K J) = 0 ∧
      (∇ ⨯ biotSavartField μ₀ K J) = fun x => μ₀ • J x := by
  rw [← curl_magnetostaticPotential_eq_biotSavart_everywhere μ₀ hK
    (hJ.of_le (by norm_num)) hJ_support]
  exact magnetostatic_maxwell_of_current μ₀ hK hJ hJ_support hDiv

/-- Ampère's law for the oriented boundary of a C² parametrized square.
The boundary and spanning square may meet the current's source region. -/
theorem biotSavart_ampere_circulation_of_current_square (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0)
    {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp))
        (squareBoundaryLoop surface hSurf.continuous) =
      μ₀ * magnetostaticFlux J surface := by
  have hA := magnetostaticPotential_contDiff_of_current μ₀ hK hJ hJ_support
  have hCurl : ContDiff ℝ 1 (∇ ⨯ magnetostaticPotential μ₀ K J) := by
    refine contDiff_euclidean.2 fun i => ?_
    have hd (k j : Fin 3) : ContDiff ℝ 1 (∂[j] (fun x => magnetostaticPotential μ₀ K J x k)) :=
      ((contDiff_euclidean.1 hA k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hd _ _).sub (hd _ _)
  rw [← curl_magnetostaticPotential_eq_biotSavart_everywhere μ₀ hK
    (hJ.of_le (by norm_num)) hJ_support, stokes_parametrizedSquare hCurl hSurf,
    (magnetostatic_maxwell_of_current μ₀ hK hJ hJ_support hDiv).2]
  simp only [magnetostaticFlux, real_inner_smul_left, intervalIntegral.integral_const_mul]

end Coelestis.Electromagnetism
