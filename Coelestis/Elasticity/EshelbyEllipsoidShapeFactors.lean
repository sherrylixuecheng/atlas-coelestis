import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# EA-14 · Confocal shape factors for a triaxial ellipsoid

For three positive semiaxes, the normalized first confocal integrals
`Iᵢ / (4π)` are the diagonal shape factors that enter the Newtonian
potential route to dilatational Eshelby strain. The kernels are integrable,
their integrals are positive, and a longer semiaxis has a smaller factor.
Their sum is one. More generally the sum over a confocal tail beginning at
`s ≥ 0` equals the original semiaxis product divided by the corresponding
confocal semiaxis product.

The sum of the kernels is the derivative of minus that product ratio.
The ratio tends to zero at infinity. The equal-semiaxis value is `1/3`.
Identification with a Newtonian volume potential and the general elastic
transmission solution are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- Ratio of the original and confocal semiaxis products. The parameter
adds `s` to each squared semiaxis. -/
noncomputable def eshelbyConfocalWeight (a : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∏ i, a i * (a i ^ 2 + s) ^ (-(1 / 2 : ℝ))

/-- Confocal kernel normalized so that the three principal factors sum to one. -/
noncomputable def eshelbyConfocalKernel (a : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  eshelbyConfocalWeight a s / (2 * (a i ^ 2 + s))

/-- First confocal integral divided by `4π` in the Eshelby convention. -/
noncomputable def eshelbyEllipsoidShape (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∫ s in Ioi (0 : ℝ), eshelbyConfocalKernel a i s

private theorem confocal_weight_pos (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 ≤ s) : 0 < eshelbyConfocalWeight a s := by
  exact Finset.prod_pos fun i _ => mul_pos (ha i)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs) _)

private theorem confocal_kernel_pos (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (i : Fin 3) {s : ℝ} (hs : 0 ≤ s) : 0 < eshelbyConfocalKernel a i s := by
  unfold eshelbyConfocalKernel
  exact div_pos (confocal_weight_pos a ha hs)
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs))

private theorem confocal_weight_neg_hasDerivAt (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => -eshelbyConfocalWeight a t)
      (∑ i, eshelbyConfocalKernel a i s) s := by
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
  have hProd := (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => hDer i)).neg
  refine hProd.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [smul_eq_mul, mul_neg, neg_div, neg_neg]
  rw [← mul_div_assoc, Finset.prod_erase_mul _ _ hi]
  rfl

private theorem confocal_weight_tendsto_zero (a : Fin 3 → ℝ) :
    Tendsto (eshelbyConfocalWeight a) atTop (𝓝 0) := by
  have h (i : Fin 3) : Tendsto (fun s : ℝ => a i * (a i ^ 2 + s) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hShift : Tendsto (fun s : ℝ => a i ^ 2 + s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa [Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp hShift).const_mul (a i))
  have hProd : Tendsto (eshelbyConfocalWeight a) atTop (𝓝 (∏ _ : Fin 3, (0 : ℝ))) :=
    tendsto_finsetProd Finset.univ (fun i _ => h i)
  simpa only [Fin.prod_univ_three, mul_zero] using hProd

private theorem confocal_weight_zero (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    eshelbyConfocalWeight a 0 = 1 := by
  unfold eshelbyConfocalWeight
  apply Finset.prod_eq_one
  intro i _
  rw [add_zero, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, abs_of_pos (ha i), mul_inv_cancel₀ (ha i).ne']

private theorem positive_integral_Ioi_zero {f : ℝ → ℝ}
    (hInt : IntegrableOn f (Ioi (0 : ℝ))) (hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < f s) :
    0 < ∫ s in Ioi (0 : ℝ), f s := by
  have hAE : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => (hpos s hs).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hAE hInt,
    Set.inter_eq_right.mpr (show Ioi (0 : ℝ) ⊆ Function.support f from
      fun s hs => (hpos s hs).ne'), Real.volume_Ioi]
  exact bot_lt_top

set_option maxHeartbeats 450000 in
/-- The individual first confocal integrals are absolutely convergent. -/
theorem eshelby_confocal_kernel_integrable (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (i : Fin 3) : IntegrableOn (eshelbyConfocalKernel a i) (Ioi (0 : ℝ)) := by
  have hDer (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t => -eshelbyConfocalWeight a t) (∑ j, eshelbyConfocalKernel a j s) s :=
    confocal_weight_neg_hasDerivAt a ha hs
  have hPos (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ ∑ j, eshelbyConfocalKernel a j s :=
    Finset.sum_nonneg fun j _ => (confocal_kernel_pos a ha j hs.le).le
  have hLim : Tendsto (fun s => -eshelbyConfocalWeight a s) atTop (𝓝 0) := by
    simpa using (confocal_weight_tendsto_zero a).neg
  have hSum := integrableOn_Ioi_deriv_of_nonneg' hDer hPos hLim
  have hWeight : ContinuousOn (eshelbyConfocalWeight a) (Ioi (0 : ℝ)) := by
    intro s hs
    have h : ContinuousAt (fun t => - -eshelbyConfocalWeight a t) s :=
      (confocal_weight_neg_hasDerivAt a ha hs.le).neg.continuousAt
    exact (show ContinuousAt (eshelbyConfocalWeight a) s by
      simpa only [neg_neg] using h).continuousWithinAt
  have hDen : Continuous (fun s : ℝ => 2 * (a i ^ 2 + s)) := by fun_prop
  have hKernel : ContinuousOn (eshelbyConfocalKernel a i) (Ioi (0 : ℝ)) :=
    hWeight.div hDen.continuousOn fun s hs =>
      mul_ne_zero two_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) hs).ne'
  refine hSum.mono' (hKernel.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (confocal_kernel_pos a ha i hs.le).le]
  exact Finset.single_le_sum (f := fun j => eshelbyConfocalKernel a j s)
    (fun j _ => (confocal_kernel_pos a ha j hs.le).le) (Finset.mem_univ i)

/-- The sum of the three tail integrals gives the confocal product ratio. -/
theorem eshelby_confocal_tail_sum (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (s : ℝ) (hs : 0 ≤ s) :
    (∑ i, ∫ t in Ioi s, eshelbyConfocalKernel a i t) = eshelbyConfocalWeight a s := by
  have hInt (i : Fin 3) : IntegrableOn (eshelbyConfocalKernel a i) (Ioi s) :=
    (eshelby_confocal_kernel_integrable a ha i).mono_set (Ioi_subset_Ioi_iff.mpr hs)
  rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
  have hLim : Tendsto (fun t => -eshelbyConfocalWeight a t) atTop (𝓝 0) := by
    simpa using (confocal_weight_tendsto_zero a).neg
  have hDer (x : ℝ) (hx : x ∈ Ici s) : HasDerivAt (fun t => -eshelbyConfocalWeight a t)
      (∑ i, eshelbyConfocalKernel a i x) x :=
    confocal_weight_neg_hasDerivAt a ha (hs.trans hx)
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hDer
    (fun t ht => Finset.sum_nonneg fun j _ => (confocal_kernel_pos a ha j (hs.trans ht.le)).le)
    hLim

/-- The three normalized shape factors have unit trace. -/
theorem eshelby_ellipsoid_shape_sum (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ i, eshelbyEllipsoidShape a i = 1 := by
  rw [show (∑ i, eshelbyEllipsoidShape a i) = ∑ i, ∫ t in Ioi (0 : ℝ),
      eshelbyConfocalKernel a i t from rfl,
    eshelby_confocal_tail_sum a ha 0 le_rfl, confocal_weight_zero a ha]

/-- Every principal shape factor is strictly positive. -/
theorem eshelby_ellipsoid_shape_pos (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (i : Fin 3) : 0 < eshelbyEllipsoidShape a i := by
  exact positive_integral_Ioi_zero (eshelby_confocal_kernel_integrable a ha i)
    (fun s hs => confocal_kernel_pos a ha i hs.le)

/-- A strictly longer semiaxis has a strictly smaller shape factor. -/
theorem eshelby_ellipsoid_shape_lt (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {i j : Fin 3} (hij : a i < a j) :
    eshelbyEllipsoidShape a j < eshelbyEllipsoidShape a i := by
  rw [← sub_pos]
  unfold eshelbyEllipsoidShape
  rw [← integral_sub (eshelby_confocal_kernel_integrable a ha i)
    (eshelby_confocal_kernel_integrable a ha j)]
  apply positive_integral_Ioi_zero
    ((eshelby_confocal_kernel_integrable a ha i).sub (eshelby_confocal_kernel_integrable a ha j))
  intro s hs
  apply sub_pos.mpr
  unfold eshelbyConfocalKernel
  have hs0 : 0 < s := hs
  have hi : 0 < 2 * (a i ^ 2 + s) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hs0)
  apply div_lt_div_of_pos_left (confocal_weight_pos a ha hs.le) hi
  exact mul_lt_mul_of_pos_left (add_lt_add_left
    (pow_lt_pow_left₀ hij (ha i).le (by decide : (2 : ℕ) ≠ 0)) s) (by norm_num)

/-- Recovery of the isotropic geometric scale at equal semiaxes. -/
theorem eshelby_ellipsoid_shape_sphere (R : ℝ) (hR : 0 < R) (i : Fin 3) :
    eshelbyEllipsoidShape (fun _ => R) i = 1 / 3 := by
  have h := eshelby_ellipsoid_shape_sum (fun _ => R) (fun _ => hR)
  have hEq (j : Fin 3) : eshelbyEllipsoidShape (fun _ => R) j =
      eshelbyEllipsoidShape (fun _ => R) i := rfl
  simp_rw [hEq, Fin.sum_univ_three] at h
  linarith

end Coelestis.Elasticity
