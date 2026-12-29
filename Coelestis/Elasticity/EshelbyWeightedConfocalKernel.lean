import Coelestis.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Coelestis.Elasticity.EshelbyEllipsoidShapeFactors

/-!
# EA-14 · Differential identity of weighted ellipsoidal confocal kernels

For three positive semiaxes, the Cartesian Laplacian of the power
`m + 1` of the confocal level deficit, multiplied by the confocal
weight, is `4 (m + 1)` times the confocal-parameter derivative of the
weighted power `m`. Both differentiations are classical at every
nonnegative parameter. The weighted confocal integrands are those of
Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, with the
Newtonian normalization used here. The theorem concerns the local
integrand; integration and weighted volume identification are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The deficit from the unit level of a confocal ellipsoid. -/
noncomputable def eshelbyConfocalDeficit (a x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  1 - eshelbyConfocalLevel a x s

private theorem weighted_confocal_weight_derivative (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (eshelbyConfocalWeight a)
      (-(eshelbyConfocalWeight a s / 2) * ∑ i, (a i ^ 2 + s)⁻¹) s := by
  let f (i : Fin 3) (t : ℝ) := a i * (a i ^ 2 + t) ^ (-(1 / 2 : ℝ))
  have hDer (i : Fin 3) : HasDerivAt (f i) (-f i s / (2 * (a i ^ 2 + s))) s := by
    have hpos : 0 < a i ^ 2 + s := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs
    have ht : HasDerivAt (fun t : ℝ => a i ^ 2 + t) 1 s :=
      (hasDerivAt_id s).const_add (a i ^ 2)
    have h := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp s
      ht).const_mul (a i)
    refine h.congr_deriv ?_
    rw [Real.rpow_sub hpos, Real.rpow_one]
    dsimp only [f]
    field_simp [hpos.ne']
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hDer i)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [smul_eq_mul, mul_neg, neg_div]
  rw [← mul_div_assoc, neg_mul, Finset.prod_erase_mul _ _ hi]
  change -(eshelbyConfocalWeight a s / (2 * (a i ^ 2 + s))) = _
  have hDen : a i ^ 2 + s ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs).ne'
  field_simp [hDen]

/-- The derivative in the confocal parameter of the weighted deficit power. -/
theorem eshelby_weighted_confocal_parameter_derivative (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    let d := fun i => a i ^ 2 + s
    let f := eshelbyConfocalDeficit a x s
    HasDerivAt (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m)
      (-(eshelbyConfocalWeight a s / 2) * (∑ i, (d i)⁻¹) * f ^ m +
        eshelbyConfocalWeight a s * (m : ℝ) * f ^ (m - 1) * (∑ i, x i ^ 2 / d i ^ 2)) s := by
  let d (i : Fin 3) := a i ^ 2 + s
  have hDen (i : Fin 3) : d i ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs).ne'
  have hQ (i : Fin 3) : HasDerivAt (fun t => x i ^ 2 / (a i ^ 2 + t))
      (-(x i ^ 2 / d i ^ 2)) s := by
    have h := ((hasDerivAt_inv (hDen i)).comp s ((hasDerivAt_id s).const_add (a i ^ 2))).const_mul (x i ^ 2)
    convert h using 1
    · ext t
      rw [Function.comp_apply, id_eq, div_eq_mul_inv]
    · dsimp only [d]
      ring
  have hF : HasDerivAt (eshelbyConfocalDeficit a x) (∑ i, x i ^ 2 / d i ^ 2) s := by
    unfold eshelbyConfocalDeficit eshelbyConfocalLevel
    simpa only [Finset.sum_neg_distrib, zero_sub, neg_neg] using
      (hasDerivAt_const s (1 : ℝ)).fun_sub (HasDerivAt.fun_sum (fun i _ => hQ i))
  refine ((weighted_confocal_weight_derivative a ha hs).mul (hF.fun_pow m)).congr_deriv ?_
  ring

private theorem weighted_confocal_deficit_fderiv (a x : Fin 3 → ℝ) (s : ℝ) :
    HasFDerivAt (fun y => eshelbyConfocalDeficit a y s)
      (∑ i, (-2 * x i / (a i ^ 2 + s)) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
  let pr (i : Fin 3) := (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
  have hQ (i : Fin 3) : HasFDerivAt (fun y : Fin 3 → ℝ => y i ^ 2 / (a i ^ 2 + s))
      ((2 * x i / (a i ^ 2 + s)) • pr i) x := by
    simp_rw [div_eq_mul_inv]
    have h := (((pr i).hasFDerivAt (x := x)).pow 2).mul_const (a i ^ 2 + s)⁻¹
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Nat.reduceSub,
      pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_smul, pr]
    ring
  unfold eshelbyConfocalDeficit eshelbyConfocalLevel
  refine ((hasFDerivAt_const (1 : ℝ) x).sub (HasFDerivAt.fun_sum (fun i _ => hQ i))).congr_fderiv ?_
  rw [zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext v
  simp only [neg_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, pr]
  ring

private theorem weighted_confocal_basis_eval (c : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, c j • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) (Pi.single i 1) = c i := by
  simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem weighted_confocal_kernel_diagonal (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (i : Fin 3) :
    let f := fun y => eshelbyConfocalDeficit a y s
    let W := eshelbyConfocalWeight a s
    let d := a i ^ 2 + s
    let F := fun y => W * f y ^ (m + 1)
    fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single i 1) =
      W * ((m : ℝ) + 1) * (4 * (m : ℝ) * f x ^ (m - 1) * x i ^ 2 / d ^ 2 - 2 * f x ^ m / d) := by
  let f := fun y => eshelbyConfocalDeficit a y s
  let W := eshelbyConfocalWeight a s
  let d := a i ^ 2 + s
  let F := fun y => W * f y ^ (m + 1)
  let b : Fin 3 → ℝ := Pi.single i 1
  let c (y : Fin 3 → ℝ) (j : Fin 3) := -2 * y j / (a j ^ 2 + s)
  let G (y : Fin 3 → ℝ) := ∑ j, c y j • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)
  have hDen : d ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs).ne'
  have hF : ContDiff ℝ 2 F := by
    unfold F f eshelbyConfocalDeficit eshelbyConfocalLevel
    fun_prop
  have hEval : (fun y => fderiv ℝ F y b) = fun y => W * ((m : ℝ) + 1) * f y ^ m * c y i := by
    funext y
    have hy : HasFDerivAt f (G y) y := weighted_confocal_deficit_fderiv a y s
    rw [((hy.pow (m + 1)).const_mul W).fderiv]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, Nat.add_sub_cancel, G, b,
      weighted_confocal_basis_eval]
    ring
  have hDirection : fderiv ℝ (fun y => fderiv ℝ F y b) x b = fderiv ℝ (fderiv ℝ F) x b b := by
    have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
    rw [fderiv_clm_apply (hD.differentiable (by norm_num) x) (differentiableAt_const b),
      (hasFDerivAt_const b x).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hC : HasFDerivAt (fun y => c y i)
      ((-2 / d) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
    have hI := (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)
    refine (hI.const_mul (-2 / d)).congr_of_eventuallyEq ?_
    filter_upwards with y
    unfold c d
    simp only [ContinuousLinearMap.proj_apply]
    ring
  have hxF : HasFDerivAt f (G x) x := weighted_confocal_deficit_fderiv a x s
  have hProduct := (((hxF.pow m).const_mul (W * ((m : ℝ) + 1))).fun_mul hC).fderiv
  change fderiv ℝ (fderiv ℝ F) x b b = _
  rw [← hDirection, hEval, hProduct]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply, b,
    Pi.single_eq_same, mul_one, G, weighted_confocal_basis_eval]
  change _ = W * ((m : ℝ) + 1) *
    (4 * (m : ℝ) * f x ^ (m - 1) * x i ^ 2 / d ^ 2 - 2 * f x ^ m / d)
  unfold c d
  field_simp [hDen]
  ring

/-- The Cartesian Laplacian raises the parameter derivative to the next weighted density power. -/
theorem eshelby_weighted_confocal_kernel_laplacian (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    let F := fun y => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a y s ^ (m + 1)
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single i 1)) =
      (4 * ((m : ℝ) + 1)) * deriv (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s := by
  let f := eshelbyConfocalDeficit a x s
  let W := eshelbyConfocalWeight a s
  let d (i : Fin 3) := a i ^ 2 + s
  change (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (fun y => W * eshelbyConfocalDeficit a y s ^ (m + 1)))
    x (Pi.single i 1) (Pi.single i 1)) = _
  have hDiag (i : Fin 3) : fderiv ℝ (fderiv ℝ (fun y => W * eshelbyConfocalDeficit a y s ^ (m + 1)))
      x (Pi.single i 1) (Pi.single i 1) = W * ((m : ℝ) + 1) *
        (4 * (m : ℝ) * f ^ (m - 1) * x i ^ 2 / d i ^ 2 - 2 * f ^ m / d i) :=
    weighted_confocal_kernel_diagonal a x ha m s hs i
  have hPar : deriv (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s =
      -(W / 2) * (∑ i, (d i)⁻¹) * f ^ m + W * (m : ℝ) * f ^ (m - 1) * (∑ i, x i ^ 2 / d i ^ 2) :=
    (eshelby_weighted_confocal_parameter_derivative a x ha m s hs).deriv
  simp_rw [hDiag]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hPar]
  have hFirst : (∑ i, 4 * (m : ℝ) * f ^ (m - 1) * x i ^ 2 / d i ^ 2) =
      (4 * (m : ℝ) * f ^ (m - 1)) * ∑ i, x i ^ 2 / d i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hSecond : (∑ i, 2 * f ^ m / d i) = (2 * f ^ m) * ∑ i, (d i)⁻¹ := by
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  rw [hFirst, hSecond]
  change W * ((m : ℝ) + 1) * _ =
    (4 * ((m : ℝ) + 1)) * (-(W / 2) * (∑ i, (d i)⁻¹) * f ^ m +
      W * (m : ℝ) * f ^ (m - 1) * (∑ i, x i ^ 2 / d i ^ 2))
  ring

end Coelestis.Elasticity
