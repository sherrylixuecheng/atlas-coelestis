import Coelestis.Elasticity.EshelbyEllipsoidInteriorPotential
import Coelestis.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Mathlib.Analysis.Asymptotics.Prod

/-!
# EA-76 · Gradient and boundary matching for the ellipsoid confocal integral

The semiaxes are positive and coordinates are along the principal axes.
The normalized confocal integral has lower limit zero on the closed
ellipsoid and the EA-74 unit-level confocal parameter outside. Splitting
the integral into one-dimensional tails gives its joint derivative in
position and cutoff. The lower-limit term vanishes at the confocal root.
At a boundary point the lower limit is bounded by a constant times
the displacement, so its vanishing first-order coefficient gives an
actual Fréchet derivative across the boundary.

The value and derivative match the EA-70 interior expression, and the
exterior gradient tends to that derivative. Identification with the volume
potential and construction of an elastic solution are outside the scope.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The normalized confocal integral with its actual spatial cutoff. -/
noncomputable def eshelbyEllipsoidConfocalPotential (a x : Fin 3 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ s in Ioi (eshelbyExteriorConfocalParameter a x),
    eshelbyConfocalWeight a s * (1 - eshelbyConfocalLevel a x s)

/-- Spatial derivative at fixed cutoff, expressed through the three first confocal tails. -/
noncomputable def eshelbyConfocalTailGradient (a x : Fin 3 → ℝ) (t : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] ℝ :=
  -∑ i : Fin 3, (x i * ∫ s in Ioi t, eshelbyConfocalKernel a i s) •
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)

private abbrev ConfocalSpace := Fin 3 → ℝ

private noncomputable def confocalTailPrimitive (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..t, f s

private theorem confocalTailPrimitive_eq (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    confocalTailPrimitive f t = ∫ s in Ioi t, f s := by
  have h := intervalIntegral.integral_interval_add_Ioi hf (hf.mono_set (Ioi_subset_Ioi_iff.mpr ht))
  unfold confocalTailPrimitive
  linarith

private theorem confocalTailPrimitive_deriv (f : ℝ → ℝ) (hf : Measurable f)
    (hCont : ∀ s : ℝ, 0 ≤ s → ContinuousAt f s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (confocalTailPrimitive f) (-f t) t := by
  have hOn : ContinuousOn f (Icc 0 t) := fun s hs => (hCont s hs.1).continuousWithinAt
  change HasDerivAt (fun u => (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..u, f s) (-f t) t
  simpa only [zero_sub] using (hasDerivAt_const t (∫ s in Ioi (0 : ℝ), f s)).fun_sub
    (intervalIntegral.integral_hasDerivAt_right (hOn.intervalIntegrable_of_Icc ht)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter (hCont t ht))

private theorem gradient_weight_measurable (a : ConfocalSpace) :
    Measurable (eshelbyConfocalWeight a) := by
  unfold eshelbyConfocalWeight
  simp only [Fin.prod_univ_three]
  fun_prop

private theorem gradient_weight_continuousAt (a : ConfocalSpace) (ha : ∀ i, 0 < a i)
    (t : ℝ) (ht : 0 ≤ t) : ContinuousAt (eshelbyConfocalWeight a) t := by
  unfold eshelbyConfocalWeight
  apply tendsto_finsetProd
  intro i _
  have hArg : ContinuousAt (fun s : ℝ => a i ^ 2 + s) t := by fun_prop
  have hPos : 0 < a i ^ 2 + t := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) ht
  exact continuousAt_const.mul
    ((Real.continuousAt_rpow_const _ _ (.inl hPos.ne')).comp hArg)

private theorem gradient_weight_integrable (a : ConfocalSpace) (ha : ∀ i, 0 < a i) :
    IntegrableOn (eshelbyConfocalWeight a) (Ioi 0) := by
  simpa using (eshelby_interior_confocal_quadratic a ha 0).1

private theorem gradient_kernel_continuousAt (a : ConfocalSpace) (ha : ∀ i, 0 < a i)
    (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) : ContinuousAt (eshelbyConfocalKernel a i) t := by
  have hDen : ContinuousAt (fun s : ℝ => 2 * (a i ^ 2 + s)) t := by fun_prop
  exact (gradient_weight_continuousAt a ha t ht).div hDen
    (mul_ne_zero two_ne_zero (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) ht).ne')

private theorem gradient_kernel_primitive_deriv (a : ConfocalSpace) (ha : ∀ i, 0 < a i)
    (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (confocalTailPrimitive (eshelbyConfocalKernel a i))
      (-eshelbyConfocalKernel a i t) t := by
  have hDen : Measurable (fun s : ℝ => 2 * (a i ^ 2 + s)) := by fun_prop
  exact confocalTailPrimitive_deriv _ ((gradient_weight_measurable a).div hDen)
    (gradient_kernel_continuousAt a ha i) ht

private noncomputable def confocalJointPotential (a : ConfocalSpace) (q : ConfocalSpace × ℝ) : ℝ :=
  (1 / 4 : ℝ) * confocalTailPrimitive (eshelbyConfocalWeight a) q.2 -
    ∑ i, (1 / 2 : ℝ) * (confocalTailPrimitive (eshelbyConfocalKernel a i) q.2 * q.1 i ^ 2)

private theorem confocal_joint_eq_integral (a x : ConfocalSpace) (ha : ∀ i, 0 < a i)
    {t : ℝ} (ht : 0 ≤ t) :
    confocalJointPotential a (x, t) =
      (1 / 4 : ℝ) * ∫ s in Ioi t, eshelbyConfocalWeight a s * (1 - eshelbyConfocalLevel a x s) := by
  let K (i : Fin 3) (s : ℝ) := eshelbyConfocalKernel a i s * x i ^ 2
  have hW := gradient_weight_integrable a ha
  have hK (i : Fin 3) := eshelby_confocal_kernel_integrable a ha i
  have hWt : IntegrableOn (eshelbyConfocalWeight a) (Ioi t) :=
    hW.mono_set (Ioi_subset_Ioi_iff.mpr ht)
  have hKt (i : Fin 3) : IntegrableOn (K i) (Ioi t) :=
    ((hK i).mono_set (Ioi_subset_Ioi_iff.mpr ht)).mul_const _
  have hSum : IntegrableOn (fun s => 2 * ∑ i, K i s) (Ioi t) :=
    (integrable_finsetSum' Finset.univ (fun i _ => hKt i)).const_mul 2
  have hSplit : EqOn
      (fun s => eshelbyConfocalWeight a s * (1 - eshelbyConfocalLevel a x s))
      (fun s => eshelbyConfocalWeight a s - 2 * ∑ i, K i s) (Ioi t) := by
    intro s hs
    change eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s)) =
      eshelbyConfocalWeight a s - 2 * ∑ i, K i s
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hPos : 0 < a i ^ 2 + s := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i))
      (ht.trans (le_of_lt hs))
    unfold K eshelbyConfocalKernel
    field_simp [hPos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hSplit, integral_sub hWt hSum, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hKt i)]
  simp only [confocalJointPotential, confocalTailPrimitive_eq _ hW ht,
    fun i => confocalTailPrimitive_eq _ (hK i) ht, K, integral_mul_const]
  rw [← Finset.mul_sum]
  ring

private theorem confocal_cutoff_data (a x : ConfocalSpace) (ha : ∀ i, 0 < a i) :
    0 ≤ eshelbyExteriorConfocalParameter a x ∧
      ContinuousAt (eshelbyExteriorConfocalParameter a) x := by
  by_cases h : eshelbyConfocalLevel a x 0 ≤ 1
  · have hAt := eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha h
    exact ⟨hAt.1.ge, hAt.2⟩
  · have hExt := lt_of_not_ge h
    exact ⟨(eshelby_exterior_confocal_parameter_unique a x ha hExt).1.le,
      (eshelby_exterior_confocal_parameter_hasFDerivAt a x ha hExt).continuousAt⟩

private theorem confocal_potential_as_joint (a : ConfocalSpace) (ha : ∀ i, 0 < a i) :
    eshelbyEllipsoidConfocalPotential a =
      fun x => confocalJointPotential a (x, eshelbyExteriorConfocalParameter a x) := by
  funext x
  exact (confocal_joint_eq_integral a x ha (confocal_cutoff_data a x ha).1).symm

private theorem confocal_interior_as_joint (a : ConfocalSpace) (ha : ∀ i, 0 < a i) :
    eshelbyInteriorConfocalPotential a = fun x => confocalJointPotential a (x, 0) := by
  funext x
  exact (confocal_joint_eq_integral a x ha le_rfl).symm

private theorem confocal_joint_deriv (a x : ConfocalSpace) (ha : ∀ i, 0 < a i)
    {t : ℝ} (ht : 0 ≤ t) :
    HasFDerivAt (confocalJointPotential a)
      (eshelbyConfocalTailGradient a x t ∘L ContinuousLinearMap.fst ℝ ConfocalSpace ℝ -
        ((1 / 4 : ℝ) * (eshelbyConfocalWeight a t * (1 - eshelbyConfocalLevel a x t))) •
          ContinuousLinearMap.snd ℝ ConfocalSpace ℝ) (x, t) := by
  let F := ContinuousLinearMap.fst ℝ ConfocalSpace ℝ
  let S := ContinuousLinearMap.snd ℝ ConfocalSpace ℝ
  let P (i : Fin 3) : ConfocalSpace →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let H (i : Fin 3) := confocalTailPrimitive (eshelbyConfocalKernel a i)
  have hW := (confocalTailPrimitive_deriv _ (gradient_weight_measurable a)
    (gradient_weight_continuousAt a ha) ht).comp_hasFDerivAt (x, t) S.hasFDerivAt
  have hT (i : Fin 3) :=
    (((gradient_kernel_primitive_deriv a ha i ht).comp_hasFDerivAt (x, t) S.hasFDerivAt).mul
      (((P i).comp F).hasFDerivAt (x := (x, t)) |>.pow 2)).const_mul (1 / 2 : ℝ)
  have hD := (hW.const_mul (1 / 4 : ℝ)).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hT i))
  refine hD.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  have hH (i : Fin 3) : H i t = ∫ s in Ioi t, eshelbyConfocalKernel a i s :=
    confocalTailPrimitive_eq _ (eshelby_confocal_kernel_integrable a ha i) ht
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply, add_apply,
    neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, eshelbyConfocalTailGradient, Function.comp_def,
    show (2 - 1 : ℕ) = 1 by norm_num, pow_one, nsmul_eq_mul, F, S, P, ← hH]
  have hK (i : Fin 3) : x i ^ 2 * eshelbyConfocalKernel a i t =
      (eshelbyConfocalWeight a t / 2) * (x i ^ 2 / (a i ^ 2 + t)) := by
    have hPos : 0 < a i ^ 2 + t := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) ht
    unfold eshelbyConfocalKernel
    field_simp [hPos.ne']
  have hTerm (i : Fin 3) :
      (1 / 2 : ℝ) * (H i t * (2 * x i * v.1 i) +
        x i ^ 2 * (-eshelbyConfocalKernel a i t * v.2)) =
          x i * H i t * v.1 i -
            ((1 / 4 : ℝ) * eshelbyConfocalWeight a t * v.2) * (x i ^ 2 / (a i ^ 2 + t)) := by
    calc
      _ = x i * H i t * v.1 i - (1 / 2 : ℝ) *
          (x i ^ 2 * eshelbyConfocalKernel a i t) * v.2 := by ring
      _ = _ := by rw [hK i]; ring
  change (1 / 4 : ℝ) * (-eshelbyConfocalWeight a t * v.2) -
    (∑ i, (1 / 2 : ℝ) * (H i t * (2 * x i * v.1 i) +
      x i ^ 2 * (-eshelbyConfocalKernel a i t * v.2))) =
      -(∑ i, x i * H i t * v.1 i) -
        (1 / 4 : ℝ) * (eshelbyConfocalWeight a t * (1 - eshelbyConfocalLevel a x t)) * v.2
  simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold eshelbyConfocalLevel
  ring

private theorem confocal_level_differentiable (a : ConfocalSpace) :
    Differentiable ℝ (fun y => eshelbyConfocalLevel a y 0) := by
  unfold eshelbyConfocalLevel
  apply Differentiable.fun_sum
  intro i _
  have hPi : Differentiable ℝ (fun y : ConfocalSpace => y i) :=
    (ContinuousLinearMap.proj i : ConfocalSpace →L[ℝ] ℝ).differentiable
  rw [show (fun y : ConfocalSpace => y i ^ 2 / (a i ^ 2 + 0)) =
    (fun y => y i ^ 2 * (a i ^ 2 + 0)⁻¹) from funext fun _ => div_eq_mul_inv _ _]
  exact (hPi.fun_pow 2).mul_const _

private theorem confocal_cutoff_le_level_gap (a y : ConfocalSpace) (ha : ∀ i, 0 < a i) :
    eshelbyExteriorConfocalParameter a y ≤ (∑ i, a i ^ 2) * |eshelbyConfocalLevel a y 0 - 1| := by
  let M := ∑ i, a i ^ 2
  have hM : 0 < M := Finset.sum_pos' (fun i _ => sq_nonneg (a i))
    ⟨0, Finset.mem_univ _, sq_pos_of_pos (ha 0)⟩
  by_cases h : eshelbyConfocalLevel a y 0 ≤ 1
  · rw [(eshelby_confocal_parameter_continuousAt_of_level_le_one a y ha h).1]
    exact mul_nonneg hM.le (abs_nonneg _)
  let l := eshelbyExteriorConfocalParameter a y
  obtain ⟨hl, hRoot, _⟩ := eshelby_exterior_confocal_parameter_unique a y ha (lt_of_not_ge h)
  have hTerm (i : Fin 3) :
      (1 + l / M) * (y i ^ 2 / (a i ^ 2 + l)) ≤ y i ^ 2 / (a i ^ 2 + 0) := by
    have hAi : 0 < a i ^ 2 := sq_pos_of_pos (ha i)
    have hDen : 0 < a i ^ 2 + l := add_pos hAi hl
    have hBound : a i ^ 2 ≤ M :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    have hMul := mul_le_mul_of_nonneg_left hBound (div_nonneg hl.le hM.le)
    rw [div_mul_cancel₀ _ hM.ne'] at hMul
    have hFrac : (1 + l / M) / (a i ^ 2 + l) ≤ 1 / a i ^ 2 := by
      apply (div_le_div_iff₀ hDen hAi).mpr
      nlinarith
    rw [add_zero]
    calc
      _ = ((1 + l / M) / (a i ^ 2 + l)) * y i ^ 2 := by ring
      _ ≤ (1 / a i ^ 2) * y i ^ 2 := mul_le_mul_of_nonneg_right hFrac (sq_nonneg _)
      _ = _ := by ring
  have hSum : (1 + l / M) * eshelbyConfocalLevel a y l ≤ eshelbyConfocalLevel a y 0 := by
    unfold eshelbyConfocalLevel
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hTerm i)
  rw [show eshelbyConfocalLevel a y l = 1 from hRoot, mul_one] at hSum
  have hL : l / M ≤ eshelbyConfocalLevel a y 0 - 1 := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
  exact ((div_le_iff₀ hM).mp hL).trans_eq (mul_comm _ _)

private theorem confocal_boundary_cutoff_isBigO (a x : ConfocalSpace) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1) :
    eshelbyExteriorConfocalParameter a =O[𝓝 x] (fun y => y - x) := by
  have hO : eshelbyExteriorConfocalParameter a =O[𝓝 x]
      (fun y => eshelbyConfocalLevel a y 0 - eshelbyConfocalLevel a x 0) := by
    refine isBigO_iff.mpr ⟨∑ i, a i ^ 2, .of_forall fun y => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hx, abs_of_nonneg (confocal_cutoff_data a y ha).1]
    exact confocal_cutoff_le_level_gap a y ha
  exact hO.trans ((confocal_level_differentiable a x).isBigO_sub)

private theorem confocal_interior_deriv (a x : ConfocalSpace) (ha : ∀ i, 0 < a i) :
    HasFDerivAt (eshelbyInteriorConfocalPotential a) (eshelbyConfocalTailGradient a x 0) x := by
  rw [confocal_interior_as_joint a ha]
  have hId : HasFDerivAt (id : ConfocalSpace → ConfocalSpace)
      (ContinuousLinearMap.id ℝ ConfocalSpace) x := hasFDerivAt_id x
  have hPair := hId.prodMk (hasFDerivAt_const (0 : ℝ) x)
  have hDer := (confocal_joint_deriv a x ha (t := 0) le_rfl).comp x hPair
  refine hDer.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp

/-- The actual spatial Fréchet derivative, including at a boundary
point, is the fixed-cutoff gradient evaluated at the spatial cutoff. -/
theorem eshelby_ellipsoid_confocal_hasFDerivAt (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) :
    HasFDerivAt (eshelbyEllipsoidConfocalPotential a)
      (eshelbyConfocalTailGradient a x (eshelbyExteriorConfocalParameter a x)) x := by
  let l := eshelbyExteriorConfocalParameter a
  let G := eshelbyConfocalTailGradient a x (l x)
  change HasFDerivAt _ G x
  have hJ := confocal_joint_deriv a x ha (confocal_cutoff_data a x ha).1
  have hExt (h : 1 < eshelbyConfocalLevel a x 0) : eshelbyConfocalLevel a x (l x) = 1 :=
    (eshelby_exterior_confocal_parameter_unique a x ha h).2.1
  rcases lt_trichotomy (eshelbyConfocalLevel a x 0) 1 with hIn | hBd | hOut
  · have hZero := (eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hIn.le).1
    have hNear : ∀ᶠ y in 𝓝 x, eshelbyConfocalLevel a y 0 < 1 :=
      ((confocal_level_differentiable a x).continuousAt.eventually_lt continuousAt_const hIn)
    have hD : HasFDerivAt (eshelbyInteriorConfocalPotential a) G x := by
      simpa only [G, l, hZero] using confocal_interior_deriv a x ha
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hNear] with y hy
    have hy0 := (eshelby_confocal_parameter_continuousAt_of_level_le_one a y ha hy.le).1
    simp [eshelbyEllipsoidConfocalPotential, eshelbyInteriorConfocalPotential, hy0, eshelbyConfocalLevel]
  · have h0 := (eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hBd.le).1
    have hRoot : eshelbyConfocalLevel a x (eshelbyExteriorConfocalParameter a x) = 1 := by
      rw [h0, hBd]
    have hJ0 : HasFDerivAt (confocalJointPotential a)
        (G ∘L ContinuousLinearMap.fst ℝ ConfocalSpace ℝ) (x, l x) := by
      simpa only [hRoot, sub_self, mul_zero, zero_smul, sub_zero, G, l] using hJ
    have hPair : Tendsto (fun y => (y, l y)) (𝓝 x) (𝓝 (x, l x)) :=
      tendsto_id.prodMk_nhds (confocal_cutoff_data a x ha).2
    have hProd : (fun y => (y, l y) - (x, l x)) =O[𝓝 x] (fun y => y - x) := by
      change (fun y => (y - x, l y - l x)) =O[𝓝 x] _
      rw [show l x = 0 from h0]
      simpa only [sub_zero] using
        (isBigO_refl (fun y : ConfocalSpace => y - x) (𝓝 x)).prod_left
          (confocal_boundary_cutoff_isBigO a x ha hBd)
    rw [confocal_potential_as_joint a ha]
    apply HasFDerivAt.of_isLittleO
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      Prod.fst_sub, ContinuousLinearMap.coe_fst', l] using
        (hJ0.isLittleO.comp_tendsto hPair).trans_isBigO hProd
  · have hJ0 : HasFDerivAt (confocalJointPotential a)
        (G ∘L ContinuousLinearMap.fst ℝ ConfocalSpace ℝ) (x, l x) := by
      have hRoot : eshelbyConfocalLevel a x (eshelbyExteriorConfocalParameter a x) = 1 :=
        hExt hOut
      simpa only [hRoot, sub_self, mul_zero, zero_smul, sub_zero, G, l] using hJ
    have hL := eshelby_exterior_confocal_parameter_hasFDerivAt a x ha hOut
    have hId : HasFDerivAt (id : ConfocalSpace → ConfocalSpace)
        (ContinuousLinearMap.id ℝ ConfocalSpace) x := hasFDerivAt_id x
    have hPair := hId.prodMk hL
    rw [confocal_potential_as_joint a ha]
    refine (hJ0.comp x hPair).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp

/-- At the unit level, the confocal potential and its actual derivative
match the interior formula. The exterior derivatives have that same trace. -/
theorem eshelby_ellipsoid_confocal_boundary_match (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1) :
    eshelbyEllipsoidConfocalPotential a x = eshelbyInteriorConfocalPotential a x ∧
    fderiv ℝ (eshelbyEllipsoidConfocalPotential a) x =
      fderiv ℝ (eshelbyInteriorConfocalPotential a) x ∧
    Tendsto (fderiv ℝ (eshelbyEllipsoidConfocalPotential a))
      (𝓝[{y | 1 < eshelbyConfocalLevel a y 0}] x)
      (𝓝 (fderiv ℝ (eshelbyInteriorConfocalPotential a) x)) := by
  let l := eshelbyExteriorConfocalParameter a
  have h0 := (eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx.le).1
  have hCont : ContinuousAt (fun y => eshelbyConfocalTailGradient a y (l y)) x := by
    have hL := (confocal_cutoff_data a x ha).2
    have hTail (i : Fin 3) :
        ContinuousAt (fun y => ∫ s in Ioi (l y), eshelbyConfocalKernel a i s) x := by
      have hP := ((gradient_kernel_primitive_deriv a ha i
        (confocal_cutoff_data a x ha).1).continuousAt).comp hL
      have hEq : (confocalTailPrimitive (eshelbyConfocalKernel a i) ∘ l) =
          (fun y => ∫ s in Ioi (l y), eshelbyConfocalKernel a i s) := by
        funext y
        exact confocalTailPrimitive_eq _ (eshelby_confocal_kernel_integrable a ha i)
          (confocal_cutoff_data a y ha).1
      rwa [hEq] at hP
    unfold eshelbyConfocalTailGradient
    apply ContinuousAt.neg
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_apply i).continuousAt.mul (hTail i)).smul continuousAt_const
  have hD := fun y => (eshelby_ellipsoid_confocal_hasFDerivAt a y ha).fderiv
  have hI := (confocal_interior_deriv a x ha).fderiv
  refine ⟨?_, ?_, ?_⟩
  · simp only [confocal_potential_as_joint a ha, confocal_interior_as_joint a ha, h0]
  · rw [hD x, hI, h0]
  · rw [show fderiv ℝ (eshelbyEllipsoidConfocalPotential a) =
        (fun y => eshelbyConfocalTailGradient a y (l y)) from funext hD, hI]
    have hLimit := hCont.continuousWithinAt (s := {y | 1 < eshelbyConfocalLevel a y 0})
    simpa only [ContinuousWithinAt, l, h0] using hLimit

end Coelestis.Elasticity
