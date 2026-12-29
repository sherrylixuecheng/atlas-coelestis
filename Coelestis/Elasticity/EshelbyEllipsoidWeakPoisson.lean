import Coelestis.Elasticity.EshelbyEllipsoidExteriorHarmonic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# EA-14 · Distributional Poisson equation of the confocal ellipsoid potential

For positive semiaxes, the normalized scalar confocal potential has
distributional Laplacian minus the characteristic function of the ellipsoid.
Both integrals are ordinary Bochner integrals against Cartesian volume.
Coordinate lines meet the interface at at most two points, so the
continuous gradient can be integrated by parts across the interface.
The interior and exterior traces of the classical Laplacian give the
volume term.

The scalar confocal model and normalization follow Di Fratta (2016),
Theorem 2.1, equations (2.3)–(2.4). The proof uses the confocal integral
directly. Identification with the Newtonian convolution and elastic
transmission are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

private abbrev Cartesian := Fin 3 → ℝ

private theorem confocal_level_continuous (a : Cartesian) :
    Continuous (fun x => eshelbyConfocalLevel a x 0) := by
  unfold eshelbyConfocalLevel
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _

private theorem confocal_cutoff_regular (a : Cartesian) (ha : ∀ i, 0 < a i) :
    (∀ x, 0 ≤ eshelbyExteriorConfocalParameter a x) ∧
      Continuous (eshelbyExteriorConfocalParameter a) := by
  have hAt (x : Cartesian) : 0 ≤ eshelbyExteriorConfocalParameter a x ∧
      ContinuousAt (eshelbyExteriorConfocalParameter a) x := by
    by_cases hx : eshelbyConfocalLevel a x 0 ≤ 1
    · obtain ⟨h0, hCont⟩ := eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx
      exact ⟨h0.ge, hCont⟩
    · have hExt := lt_of_not_ge hx
      exact ⟨(eshelby_exterior_confocal_parameter_unique a x ha hExt).1.le,
        (eshelby_exterior_confocal_parameter_hasFDerivAt a x ha hExt).continuousAt⟩
  exact ⟨fun x => (hAt x).1, continuous_iff_continuousAt.mpr fun x => (hAt x).2⟩

private noncomputable def confocalTailAt (a x : Cartesian) (i : Fin 3) : ℝ :=
  ∫ s in Ioi (eshelbyExteriorConfocalParameter a x), eshelbyConfocalKernel a i s

private theorem confocal_tail_continuous (a : Cartesian) (ha : ∀ i, 0 < a i) (i : Fin 3) :
    Continuous (fun x => confocalTailAt a x i) := by
  have ⟨hNonneg, hCont⟩ := confocal_cutoff_regular a ha
  exact (eshelby_confocal_kernel_integrable a ha i).continuousOn_Ici_primitive_Ioi.comp_continuous
    hCont hNonneg

private theorem continuous_confocal_gradient (a : Cartesian) (ha : ∀ i, 0 < a i) :
    Continuous (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) := by
  have hGrad : fderiv ℝ (eshelbyEllipsoidConfocalPotential a) =
      fun x => eshelbyConfocalTailGradient a x (eshelbyExteriorConfocalParameter a x) :=
    funext fun x => (eshelby_ellipsoid_confocal_hasFDerivAt a x ha).fderiv
  rw [hGrad]
  unfold eshelbyConfocalTailGradient
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).mul (confocal_tail_continuous a ha i)).smul continuous_const

private noncomputable def confocalDirection (a x : Cartesian) (i : Fin 3) : ℝ :=
  x i / (a i ^ 2 + eshelbyExteriorConfocalParameter a x)

private noncomputable def confocalBulkDiagonal (a x : Cartesian) (i : Fin 3) : ℝ :=
  if 1 < eshelbyConfocalLevel a x 0 then
    -confocalTailAt a x i +
      eshelbyConfocalWeight a (eshelbyExteriorConfocalParameter a x) *
        (confocalDirection a x i ^ 2 / ∑ j, confocalDirection a x j ^ 2)
  else -eshelbyEllipsoidShape a i

private theorem confocal_bulk_measurable (a : Cartesian) (ha : ∀ i, 0 < a i) (i : Fin 3) :
    Measurable (fun x => confocalBulkDiagonal a x i) := by
  have hl := (confocal_cutoff_regular a ha).2.measurable
  have hU (j : Fin 3) : Measurable (fun x => confocalDirection a x j) :=
    (continuous_apply j).measurable.div (measurable_const.add hl)
  have hW : Measurable (eshelbyConfocalWeight a) := by
    unfold eshelbyConfocalWeight
    simp only [Fin.prod_univ_three]
    fun_prop
  unfold confocalBulkDiagonal
  refine Measurable.ite (isOpen_lt continuous_const (confocal_level_continuous a)).measurableSet
    ?_ measurable_const
  exact (confocal_tail_continuous a ha i).measurable.neg.add
    ((hW.comp hl).mul ((hU i).pow_const 2 |>.div (Finset.measurable_sum _
      fun j _ => (hU j).pow_const 2)))

private theorem confocal_bulk_bound (a x : Cartesian) (ha : ∀ i, 0 < a i) (i : Fin 3) :
    ‖confocalBulkDiagonal a x i‖ ≤ 1 := by
  unfold confocalBulkDiagonal
  split_ifs with hExt
  · let l := eshelbyExteriorConfocalParameter a x
    let W := eshelbyConfocalWeight a l
    let U (j : Fin 3) := confocalDirection a x j
    have hl : 0 ≤ l := (eshelby_exterior_confocal_parameter_unique a x ha hExt).1.le
    have hWeightNonneg : 0 ≤ W := by
      unfold W eshelbyConfocalWeight
      exact Finset.prod_nonneg fun j _ => mul_nonneg (ha j).le
        (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hl) _)
    have hWeightBound : W ≤ 1 := by
      unfold W eshelbyConfocalWeight
      calc
        _ ≤ ∏ j : Fin 3, (1 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro j _
            exact mul_nonneg (ha j).le (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hl) _)
          · intro j _
            calc
              _ ≤ a j * (a j ^ 2) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (ha j))
                    (le_add_of_nonneg_right hl) (by norm_num)) (ha j).le
              _ = 1 := by
                rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs,
                  abs_of_pos (ha j), mul_inv_cancel₀ (ha j).ne']
        _ = 1 := by simp
    have hTailNonneg (j : Fin 3) : 0 ≤ confocalTailAt a x j := by
      apply setIntegral_nonneg measurableSet_Ioi
      intro s hs
      have hsPos : 0 < s := hl.trans_lt hs
      unfold eshelbyConfocalKernel eshelbyConfocalWeight
      exact div_nonneg (Finset.prod_nonneg fun k _ => mul_nonneg (ha k).le
        (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hsPos.le) _))
        (by positivity)
    have hTailBound : confocalTailAt a x i ≤ W := by
      change confocalTailAt a x i ≤ eshelbyConfocalWeight a l
      rw [← eshelby_confocal_tail_sum a ha l hl]
      exact Finset.single_le_sum (fun j _ => hTailNonneg j) (Finset.mem_univ i)
    have hSquare : U i ^ 2 ≤ ∑ j, U j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (U j)) (Finset.mem_univ i)
    have hRatioNonneg : 0 ≤ U i ^ 2 / ∑ j, U j ^ 2 :=
      div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg (U j))
    have hRatioBound : U i ^ 2 / ∑ j, U j ^ 2 ≤ 1 := by
      have hDen : 0 ≤ ∑ j, U j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (U j)
      rcases hDen.eq_or_lt with hZero | hPos
      · simp [← hZero]
      · exact (div_le_iff₀ hPos).2 (by simpa only [one_mul] using hSquare)
    have hCorrectionNonneg : 0 ≤ W * (U i ^ 2 / ∑ j, U j ^ 2) :=
      mul_nonneg hWeightNonneg hRatioNonneg
    have hCorrectionBound : W * (U i ^ 2 / ∑ j, U j ^ 2) ≤ W := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatioBound hWeightNonneg
    change ‖-confocalTailAt a x i + W * (U i ^ 2 / ∑ j, U j ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hTailNonneg i]
  · have hPos (j : Fin 3) := eshelby_ellipsoid_shape_pos a ha j
    have hLe : eshelbyEllipsoidShape a i ≤ 1 := by
      rw [← eshelby_ellipsoid_shape_sum a ha]
      exact Finset.single_le_sum (fun j _ => (hPos j).le) (Finset.mem_univ i)
    simpa only [norm_neg, Real.norm_eq_abs, abs_of_pos (hPos i)] using hLe

private theorem confocal_bulk_actual (a x : Cartesian) (ha : ∀ i, 0 < a i) (i : Fin 3)
    (hx : eshelbyConfocalLevel a x 0 ≠ 1) :
    DifferentiableAt ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x ∧
      fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x
        (Pi.single i 1) (Pi.single i 1) = confocalBulkDiagonal a x i := by
  have hEval (c : Fin 3 → ℝ) :
      (∑ j, c j * (Pi.single i (1 : ℝ) : Cartesian) j) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hDiag (c : Fin 3 → ℝ) :
      (∑ j, c j * (Pi.single i (1 : ℝ) : Cartesian) j * (Pi.single i (1 : ℝ) : Cartesian) j) =
        c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  by_cases hExt : 1 < eshelbyConfocalLevel a x 0
  · refine ⟨(eshelby_exterior_confocal_harmonic a x ha hExt).1, ?_⟩
    rw [eshelby_exterior_confocal_hessian a x _ _ ha hExt, confocalBulkDiagonal, ite_eq_left hExt]
    dsimp only
    simp only [hEval, Pi.single_eq_same, mul_one]
    simp only [confocalTailAt, confocalDirection, div_eq_mul_inv]
    ring
  · have hInt : eshelbyConfocalLevel a x 0 < 1 := lt_of_le_of_ne (le_of_not_gt hExt) hx
    have hInside : ∀ᶠ y in 𝓝 x, eshelbyConfocalLevel a y 0 < 1 :=
      (confocal_level_continuous a).continuousAt.eventually_lt continuousAt_const hInt
    have hGrad : fderiv ℝ (eshelbyEllipsoidConfocalPotential a) =ᶠ[𝓝 x]
        fun y => eshelbyConfocalTailGradient a y 0 := by
      filter_upwards [hInside] with y hy
      rw [(eshelby_ellipsoid_confocal_hasFDerivAt a y ha).fderiv,
        (eshelby_confocal_parameter_continuousAt_of_level_le_one a y ha (le_of_lt hy)).1]
    have hAff : DifferentiableAt ℝ (fun y => eshelbyConfocalTailGradient a y 0) x := by
      unfold eshelbyConfocalTailGradient
      apply DifferentiableAt.neg
      apply DifferentiableAt.fun_sum
      intro j _
      exact (((ContinuousLinearMap.proj j : Cartesian →L[ℝ] ℝ).differentiableAt).mul_const _).smul
        (differentiableAt_const _)
    have hPot : eshelbyEllipsoidConfocalPotential a =ᶠ[𝓝 x] eshelbyInteriorConfocalPotential a := by
      filter_upwards [hInside] with y hy
      simp only [eshelbyEllipsoidConfocalPotential, eshelbyInteriorConfocalPotential, eshelbyConfocalLevel,
        (eshelby_confocal_parameter_continuousAt_of_level_le_one a y ha (le_of_lt hy)).1]
    refine ⟨hAff.congr_of_eventuallyEq hGrad, ?_⟩
    rw [(hPot.fderiv (𝕜 := ℝ)).fderiv_eq, eshelby_interior_confocal_hessian a ha,
      hDiag, confocalBulkDiagonal, ite_eq_right hExt]

private theorem sum_confocal_bulk (a x : Cartesian) (ha : ∀ i, 0 < a i) :
    (∑ i, confocalBulkDiagonal a x i) = if eshelbyConfocalLevel a x 0 ≤ 1 then -1 else 0 := by
  by_cases h : eshelbyConfocalLevel a x 0 ≤ 1
  · simp only [confocalBulkDiagonal, not_lt.mpr h, ite_false, ite_eq_left h,
      Finset.sum_neg_distrib, eshelby_ellipsoid_shape_sum a ha]
  · have hExt := lt_of_not_ge h
    have hEq (i : Fin 3) := (confocal_bulk_actual a x ha i hExt.ne').2
    simp only [ite_eq_right h, ← hEq]
    exact (eshelby_exterior_confocal_harmonic a x ha hExt).2

private theorem insertNth_affine (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    (i.insertNth t q : Cartesian) = i.insertNth 0 q + t • Pi.single i 1 := by
  rw [funext_iff, i.forall_iff_succAbove]
  constructor
  · simp
  · intro j
    simp

private theorem insertNth_hasDerivAt (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (i.insertNth s q : Cartesian)) (Pi.single i 1) t := by
  rw [show (fun s => (i.insertNth s q : Cartesian)) = fun s => i.insertNth 0 q + s • Pi.single i 1
    from funext (insertNth_affine i q)]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Cartesian)).const_add (i.insertNth 0 q)

private theorem insertNth_isometry (i : Fin 3) (q : Fin 2 → ℝ) :
    Isometry (fun t => (i.insertNth t q : Cartesian)) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm, insertNth_affine i q s, insertNth_affine i q t, add_sub_add_left_eq_sub,
    ← sub_smul, norm_smul, Pi.norm_single, norm_one, mul_one, ← dist_eq_norm]

private theorem confocal_interface_countable_on_line (a : Cartesian) (ha : ∀ i, 0 < a i)
    (i : Fin 3) (q : Fin 2 → ℝ) :
    {t : ℝ | eshelbyConfocalLevel a (i.insertNth t q) 0 = 1}.Countable := by
  let S := {t : ℝ | eshelbyConfocalLevel a (i.insertNth t q) 0 = 1}
  change S.Countable
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨t₀, ht₀⟩
  · rw [hEmpty]
    exact countable_empty
  have hLevel (t : ℝ) : eshelbyConfocalLevel a (i.insertNth t q) 0 =
      t ^ 2 / a i ^ 2 + ∑ j, q j ^ 2 / a (i.succAbove j) ^ 2 := by
    unfold eshelbyConfocalLevel
    rw [Fin.sum_univ_succAbove (fun j => (i.insertNth t q : Cartesian) j ^ 2 / (a j ^ 2 + 0)) i]
    simp
  refine (Set.Finite.countable (s := {t₀, -t₀}) (by simp)).mono ?_
  intro t ht
  change eshelbyConfocalLevel a (i.insertNth t q) 0 = 1 at ht
  change eshelbyConfocalLevel a (i.insertNth t₀ q) 0 = 1 at ht₀
  rw [hLevel] at ht ht₀
  have hEq : t ^ 2 / a i ^ 2 = t₀ ^ 2 / a i ^ 2 := by linarith
  have hSquares := (div_left_inj₀ (sq_pos_of_pos (ha i)).ne').mp hEq
  simpa only [mem_insert_iff, mem_singleton_iff] using (sq_eq_sq_iff_eq_or_eq_neg.mp hSquares)

private theorem integral_derivative_off_countable_zero (g j : ℝ → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hjc : HasCompactSupport j)
    (hj : Integrable j) (S : Set ℝ) (hS : S.Countable)
    (hDer : ∀ t ∉ S, HasDerivAt g (j t) t) :
    (∫ t, j t) = 0 := by
  obtain ⟨C, hC⟩ := (hgc.isCompact.union hjc.isCompact).isBounded.exists_norm_le
  let R : ℝ := max C 0 + 1
  have hRC : C < R := by dsimp only [R]; linarith [le_max_left C 0]
  have hR : 0 < R := by dsimp only [R]; linarith [le_max_right C 0]
  have hOutside (t : ℝ) (ht : t ≤ -R ∨ R ≤ t) : g t = 0 ∧ j t = 0 := by
    have hBig : C < ‖t‖ := by
      rw [Real.norm_eq_abs]
      rcases ht with ht | ht
      · exact hRC.trans_le ((by simpa only [neg_neg] using neg_le_neg ht : R ≤ -t).trans
          (neg_le_abs t))
      · exact hRC.trans_le (ht.trans (le_abs_self t))
    exact ⟨image_eq_zero_of_notMem_tsupport (fun hm => hBig.not_ge (hC t (Or.inl hm))),
      image_eq_zero_of_notMem_tsupport (fun hm => hBig.not_ge (hC t (Or.inr hm)))⟩
  have hSupp : Function.support j ⊆ Ioc (-R) R := by
    intro t ht
    refine ⟨?_, ?_⟩
    · exact lt_of_not_ge fun h => ht (hOutside t (Or.inl h)).2
    · exact le_of_not_gt fun h => ht (hOutside t (Or.inr h.le)).2
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hSupp,
    integral_eq_of_hasDerivAt_off_countable_of_le g j (by linarith) hS hg.continuousOn
      (fun t ht => hDer t ht.2) hj.intervalIntegrable,
    (hOutside R (Or.inr le_rfl)).1, (hOutside (-R) (Or.inl le_rfl)).1, sub_zero]

private theorem integral_confocal_slice_derivative_zero (a : Cartesian) (ha : ∀ i, 0 < a i)
    (i : Fin 3) (g J : Cartesian → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hJc : HasCompactSupport J) (hJ : Integrable J)
    (hDer : ∀ (q : Fin 2 → ℝ) (t : ℝ), eshelbyConfocalLevel a (i.insertNth t q) 0 ≠ 1 →
      HasDerivAt (fun s => g (i.insertNth s q)) (J (i.insertNth t q)) t) :
    (∫ x, J x) = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hMP : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hProduct : Integrable (J ∘ e) ((volume : Measure ℝ).prod volume) :=
    (hMP.integrable_comp_emb e.measurableEmbedding).mpr hJ
  rw [← hMP.integral_comp e.measurableEmbedding J]
  change (∫ p, (J ∘ e) p ∂(volume : Measure ℝ).prod volume) = 0
  rw [integral_prod_symm _ hProduct]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hProduct.prod_left_ae] with q hLine
  change (∫ t, J (i.insertNth t q)) = 0
  have hEmb := (insertNth_isometry i q).isClosedEmbedding
  exact integral_derivative_off_countable_zero _ _
    (hg.comp (insertNth_isometry i q).continuous)
    (hgc.comp_isClosedEmbedding hEmb) (hJc.comp_isClosedEmbedding hEmb) hLine _
    (confocal_interface_countable_on_line a ha i q) (hDer q)

/-- The distributional Laplacian of the confocal expression is minus unit
density on the closed ellipsoid, with no term supported on the interface. -/
theorem eshelby_ellipsoid_confocal_weak_poisson (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyEllipsoidConfocalPotential a x *
        ∑ i : Fin 3, fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1)) =
      -(∫ x in {x | eshelbyConfocalLevel a x 0 ≤ 1}, φ x) := by
  classical
  let Φ := eshelbyEllipsoidConfocalPotential a
  let e (i : Fin 3) : Cartesian := Pi.single i 1
  let g (i : Fin 3) (x : Cartesian) := fderiv ℝ Φ x (e i)
  let k (i : Fin 3) (x : Cartesian) := fderiv ℝ φ x (e i)
  let D (i : Fin 3) (x : Cartesian) := confocalBulkDiagonal a x i
  have hΦd (x : Cartesian) : DifferentiableAt ℝ Φ x :=
    (eshelby_ellipsoid_confocal_hasFDerivAt a x ha).differentiableAt
  have hΦ : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (hΦd x).continuousAt
  have hGradient := continuous_confocal_gradient a ha
  have hg (i : Fin 3) : Continuous (g i) := hGradient.clm_apply continuous_const
  have hφGradient : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  let eval (i : Fin 3) : (Cartesian →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ) (e i)
  have hk (i : Fin 3) : ContDiff ℝ 1 (k i) := (eval i).contDiff.comp hφGradient
  have hkc (i : Fin 3) : HasCompactSupport (k i) := hφc.fderiv_apply ℝ (e i)
  have hHessφ (i : Fin 3) (x : Cartesian) :
      fderiv ℝ (k i) x (e i) = fderiv ℝ (fderiv ℝ φ) x (e i) (e i) := by
    have hh := (eval i).hasFDerivAt.comp x
      ((hφGradient.differentiable (by norm_num) x).hasFDerivAt)
    have hEq := congrArg (fun L : Cartesian →L[ℝ] ℝ => L (e i)) hh.fderiv
    exact hEq
  have hDφ (i : Fin 3) : Integrable (fun x => D i x * φ x) := by
    refine (hφ.continuous.integrable_of_hasCompactSupport hφc).norm.mono'
      (((confocal_bulk_measurable a ha i).mul hφ.continuous.measurable).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (confocal_bulk_bound a x ha i)
  have hgk (i : Fin 3) : Integrable (fun x => g i x * k i x) :=
    ((hg i).mul (hk i).continuous).integrable_of_hasCompactSupport
      ((hkc i).mul_left (f := g i))
  have hΦk' (i : Fin 3) : Integrable (fun x => Φ x * fderiv ℝ (k i) x (e i)) := by
    have hCont : Continuous (fun x => fderiv ℝ (k i) x (e i)) :=
      ((hk i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hΦ.mul hCont).integrable_of_hasCompactSupport
      (((hkc i).fderiv_apply ℝ (e i)).mul_left (f := Φ))
  have hΦk (i : Fin 3) : Integrable (fun x => Φ x * k i x) :=
    (hΦ.mul (hk i).continuous).integrable_of_hasCompactSupport
      ((hkc i).mul_left (f := Φ))
  have hParts (i : Fin 3) : (∫ x, Φ x * fderiv ℝ (k i) x (e i)) =
      ∫ x, D i x * φ x := by
    let J := fun x => D i x * φ x + g i x * k i x
    have hZero : (∫ x, J x) = 0 := by
      apply integral_confocal_slice_derivative_zero a ha i (fun x => g i x * φ x) J
        ((hg i).mul hφ.continuous) (hφc.mul_left (f := g i))
        ((hφc.mul_left (f := D i)).add ((hkc i).mul_left (f := g i)))
        ((hDφ i).add (hgk i))
      intro q t ht
      let x : Cartesian := i.insertNth t q
      have hLine := insertNth_hasDerivAt i q t
      have hBulk := confocal_bulk_actual a x ha i ht
      have hG := ((eval i).hasFDerivAt.comp x hBulk.1.hasFDerivAt).comp_hasDerivAt t hLine
      have hG' : HasDerivAt (fun s => g i (i.insertNth s q)) (D i x) t := by
        have hh : HasDerivAt (fun s => g i (i.insertNth s q))
            (fderiv ℝ (fderiv ℝ Φ) x (e i) (e i)) t := hG
        rw [hBulk.2] at hh
        exact hh
      have hTest : HasDerivAt (fun s => φ (i.insertNth s q)) (k i x) t :=
        ((hφ.differentiable (by norm_num) x).hasFDerivAt).comp_hasDerivAt t hLine
      exact hG'.mul hTest
    rw [integral_add (hDφ i) (hgk i)] at hZero
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (hgk i) (hΦk' i) (hΦk i) (fun x _ => hΦd x)
      (fun x _ => (hk i).differentiable (by norm_num) x)
    linarith
  change (∫ x, Φ x * ∑ i, fderiv ℝ (fderiv ℝ φ) x (e i) (e i)) = _
  simp_rw [← hHessφ, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hΦk' i)]
  simp_rw [hParts]
  rw [← integral_finsetSum _ (fun i _ => hDφ i)]
  simp_rw [← Finset.sum_mul, show ∀ x, (∑ i, D i x) =
    if eshelbyConfocalLevel a x 0 ≤ 1 then -1 else 0 from fun x => sum_confocal_bulk a x ha]
  let Ω : Set Cartesian := {x | eshelbyConfocalLevel a x 0 ≤ 1}
  have hΩ : MeasurableSet Ω := (isClosed_le (confocal_level_continuous a) continuous_const).measurableSet
  rw [← integral_neg, ← integral_indicator hΩ]
  congr 1
  funext x
  by_cases hx : eshelbyConfocalLevel a x 0 ≤ 1 <;> simp [Ω, hx]

end Coelestis.Elasticity
