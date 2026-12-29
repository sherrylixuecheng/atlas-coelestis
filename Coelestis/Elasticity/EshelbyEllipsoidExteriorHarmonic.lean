import Coelestis.Elasticity.EshelbyEllipsoidPotentialGradient

/-!
# EA-77 · Exterior Hessian and harmonicity of the confocal ellipsoid integral

For positive semiaxes and an exterior point, the confocal parameter is
strictly positive. Differentiating the actual EA-76 gradient yields a
negative diagonal term formed by the three first confocal tails and a
rank-one term from the moving lower limit. For the Cartesian trace, the
trace of the rank-one term is the confocal weight, while the sum of the
tails is exactly that weight by EA-69. The classical exterior Laplacian
therefore vanishes.

The result concerns the displayed integral on the exterior. It does not
assert second-derivative matching at the boundary, identify the volume
potential, or construct the elastic transmission solution.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

private abbrev ExteriorSpace := Fin 3 → ℝ

private theorem exterior_kernel_tail_hasDerivAt (a : ExteriorSpace) (ha : ∀ i, 0 < a i)
    (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ s in Ioi r, eshelbyConfocalKernel a i s)
      (-eshelbyConfocalKernel a i t) t := by
  let f := eshelbyConfocalKernel a i
  have hW (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ContinuousAt (eshelbyConfocalWeight a) r := by
    unfold eshelbyConfocalWeight
    apply tendsto_finsetProd
    intro j _
    have hArg : ContinuousAt (fun s : ℝ => a j ^ 2 + s) r := by fun_prop
    have hPos : 0 < a j ^ 2 + r := add_pos (sq_pos_of_pos (ha j)) hr
    exact continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (.inl hPos.ne')).comp hArg)
  have hC (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ContinuousAt f r := by
    have hDen : ContinuousAt (fun s : ℝ => 2 * (a i ^ 2 + s)) r := by fun_prop
    exact (hW r hr).div hDen (mul_ne_zero two_ne_zero (add_pos (sq_pos_of_pos (ha i)) hr).ne')
  have hMeas : StronglyMeasurableAtFilter f (𝓝 t) :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hC t ht
  have hDer := intervalIntegral.integral_hasDerivAt_right
    (a := t) (b := t) (IntervalIntegrable.refl (f := f)) hMeas (hC t ht)
  have hPrim : HasDerivAt (fun r => (∫ s in Ioi t, f s) - ∫ s in t..r, f s) (-f t) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (∫ s in Ioi t, f s)).fun_sub hDer
  refine hPrim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  have hInt := eshelby_confocal_kernel_integrable a ha i
  have h := intervalIntegral.integral_interval_add_Ioi
    (hInt.mono_set (Ioi_subset_Ioi_iff.mpr ht.le))
    (hInt.mono_set (Ioi_subset_Ioi_iff.mpr (le_of_lt hr)))
  change (∫ s in Ioi r, f s) = (∫ s in Ioi t, f s) - ∫ s in t..r, f s
  linarith

private theorem exterior_confocal_direction_pos (a x : ExteriorSpace) (ha : ∀ i, 0 < a i)
    (hx : 1 < eshelbyConfocalLevel a x 0) :
    0 < ∑ i, (x i / (a i ^ 2 + eshelbyExteriorConfocalParameter a x)) ^ 2 := by
  have ht := (eshelby_exterior_confocal_parameter_unique a x ha hx).1
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hZero
    norm_num [eshelbyConfocalLevel, hZero] at hx
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero
      (div_ne_zero hi (add_pos (sq_pos_of_pos (ha i)) ht).ne')⟩

private theorem exterior_gradient_has_derivative (a x : ExteriorSpace) (ha : ∀ i, 0 < a i)
    (hx : 1 < eshelbyConfocalLevel a x 0) :
    let t := eshelbyExteriorConfocalParameter a x
    let u := fun i => x i / (a i ^ 2 + t)
    ∃ H : ExteriorSpace →L[ℝ] (ExteriorSpace →L[ℝ] ℝ),
      HasFDerivAt (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) H x ∧
      ∀ v w, H v w =
        -(∑ i, (∫ s in Ioi t, eshelbyConfocalKernel a i s) * v i * w i) +
          (eshelbyConfocalWeight a t / ∑ i, u i ^ 2) *
            (∑ i, u i * v i) * (∑ i, u i * w i) := by
  dsimp only
  let l := eshelbyExteriorConfocalParameter a
  let t := l x
  let u (i : Fin 3) := x i / (a i ^ 2 + t)
  let B := ∑ i, u i ^ 2
  let T (i : Fin 3) (s : ℝ) := ∫ r in Ioi s, eshelbyConfocalKernel a i r
  let P (i : Fin 3) : ExteriorSpace →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let U : ExteriorSpace →L[ℝ] ℝ := ∑ i, u i • P i
  let C := eshelbyConfocalWeight a t / B
  have ht : 0 < t := (eshelby_exterior_confocal_parameter_unique a x ha hx).1
  have hB : 0 < B := exterior_confocal_direction_pos a x ha hx
  have hu (v : ExteriorSpace) : U v = ∑ i, u i * v i := by
    simp [U, P, smul_eq_mul]
  have hCutoff : HasFDerivAt l ((2 / B : ℝ) • U) x := by
    have h := eshelby_exterior_confocal_parameter_hasFDerivAt a x ha hx
    dsimp only at h
    refine h.congr_fderiv ?_
    change ((∑ i, x i ^ 2 / (a i ^ 2 + t) ^ 2)⁻¹ •
      ∑ i, (2 * x i / (a i ^ 2 + t)) • P i) = _
    have hNorm : (∑ i, x i ^ 2 / (a i ^ 2 + t) ^ 2) = B := by
      simp only [B, u, div_pow]
    have hHead : (∑ i, (2 * x i / (a i ^ 2 + t)) • P i) = (2 : ℝ) • U := by
      change _ = (2 : ℝ) • ∑ i, u i • P i
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
      congr 1
      ring
    rw [hNorm, hHead, smul_smul]
    congr 1
    ring
  let D (i : Fin 3) : ExteriorSpace →L[ℝ] ℝ := T i t • P i - (C * u i) • U
  have hTerm (i : Fin 3) :
      HasFDerivAt (fun y : ExteriorSpace => y i * T i (l y)) (D i) x := by
    have hP : HasFDerivAt (fun y : ExteriorSpace => y i) (P i) x := (P i).hasFDerivAt
    have hTail := (exterior_kernel_tail_hasDerivAt a ha i ht).comp_hasFDerivAt x hCutoff
    have hK : x i * eshelbyConfocalKernel a i t * (2 / B) = C * u i := by
      have hPos := add_pos (sq_pos_of_pos (ha i)) ht
      dsimp only [C, u, eshelbyConfocalKernel]
      field_simp [hB.ne', hPos.ne']
    refine (hP.mul hTail).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change x i * (-eshelbyConfocalKernel a i t * ((2 / B) * U v)) +
      T i t * v i = T i t * v i - (C * u i) * U v
    rw [← hK]
    ring
  have hGrad : fderiv ℝ (eshelbyEllipsoidConfocalPotential a) =
      fun y => -(∑ i, (y i * T i (l y)) • P i) := by
    funext y
    exact (eshelby_ellipsoid_confocal_hasFDerivAt a y ha).fderiv
  let H : ExteriorSpace →L[ℝ] (ExteriorSpace →L[ℝ] ℝ) :=
    -(∑ i, (D i).smulRight (P i))
  refine ⟨H, ?_, ?_⟩
  · rw [hGrad]
    exact (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hTerm i).smul_const (P i))).neg
  · intro v w
    have he (i : Fin 3) :
        (T i t * v i - (C * u i) * U v) * w i =
          T i t * v i * w i - (C * U v) * (u i * w i) := by ring
    change H v w = -(∑ i, T i t * v i * w i) + C * (∑ i, u i * v i) * (∑ i, u i * w i)
    simp only [H, D, neg_apply, sum_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
      smul_eq_mul, P, ContinuousLinearMap.proj_apply]
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hu v]
    ring

/-- The actual second Fréchet derivative on the exterior, evaluated on
two Cartesian directions. -/
theorem eshelby_exterior_confocal_hessian (a x v w : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : 1 < eshelbyConfocalLevel a x 0) :
    let t := eshelbyExteriorConfocalParameter a x
    let u := fun i => x i / (a i ^ 2 + t)
    fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x v w =
      -(∑ i, (∫ s in Ioi t, eshelbyConfocalKernel a i s) * v i * w i) +
        (eshelbyConfocalWeight a t / ∑ i, u i ^ 2) *
          (∑ i, u i * v i) * (∑ i, u i * w i) := by
  obtain ⟨H, hH, he⟩ := exterior_gradient_has_derivative a x ha hx
  rw [hH.fderiv]
  exact he v w

/-- At every exterior point, the first derivative is differentiable and
the classical Cartesian Laplacian of the confocal integral vanishes. -/
theorem eshelby_exterior_confocal_harmonic (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : 1 < eshelbyConfocalLevel a x 0) :
    DifferentiableAt ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x ∧
      (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x
        (Pi.single i 1) (Pi.single i 1)) = 0 := by
  obtain ⟨H, hH, he⟩ := exterior_gradient_has_derivative a x ha hx
  refine ⟨hH.differentiableAt, ?_⟩
  rw [hH.fderiv]
  let t := eshelbyExteriorConfocalParameter a x
  let u (i : Fin 3) := x i / (a i ^ 2 + t)
  let B := ∑ i, u i ^ 2
  let T (i : Fin 3) := ∫ s in Ioi t, eshelbyConfocalKernel a i s
  let C := eshelbyConfocalWeight a t / B
  have hB : 0 < B := exterior_confocal_direction_pos a x ha hx
  have hC : C * B = eshelbyConfocalWeight a t := div_mul_cancel₀ _ hB.ne'
  have hSum : ∑ i, T i = eshelbyConfocalWeight a t :=
    eshelby_confocal_tail_sum a ha t (eshelby_exterior_confocal_parameter_unique a x ha hx).1.le
  have hUnit (i : Fin 3) : (∑ j, u j * (Pi.single i (1 : ℝ) : ExteriorSpace) j) = u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hDiag (i : Fin 3) :
      (∑ j, T j * (Pi.single i (1 : ℝ) : ExteriorSpace) j *
        (Pi.single i (1 : ℝ) : ExteriorSpace) j) = T i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hEl (i : Fin 3) : H (Pi.single i 1) (Pi.single i 1) = -T i + C * u i ^ 2 := by
    have hLocal := he (Pi.single i 1) (Pi.single i 1)
    change H (Pi.single i 1) (Pi.single i 1) =
      -(∑ j, T j * (Pi.single i (1 : ℝ) : ExteriorSpace) j *
        (Pi.single i (1 : ℝ) : ExteriorSpace) j) +
      C * (∑ j, u j * (Pi.single i (1 : ℝ) : ExteriorSpace) j) *
        (∑ j, u j * (Pi.single i (1 : ℝ) : ExteriorSpace) j) at hLocal
    rw [hDiag, hUnit] at hLocal
    rw [hLocal]
    ring
  simp_rw [hEl, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  change -(∑ i, T i) + C * B = 0
  rw [hSum, hC, neg_add_cancel]

end Coelestis.Elasticity
