import Coelestis.Elasticity.EshelbyWeightedConfocalTail
import Coelestis.Elasticity.EshelbyWeightedConfocalWeakKernel
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# EA-14 · Weak Poisson equation for the weighted confocal potential

For positive semiaxes and a positive integer density power, the weak
Laplacian of the normalized weighted confocal potential is the negative
clipped power of the ellipsoidal deficit. An integrable majorant for each
of the two pairings permits Fubini over the confocal parameter. Integration
of the parameter derivative gives the bulk density. See Bollimpalli
(2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, for the weighted confocal
potential. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter InnerProductSpace Laplacian MeasureTheory Set WithLp

namespace Coelestis.Elasticity

private abbrev Cartesian := Fin 3 → ℝ

set_option maxHeartbeats 600000 in
private theorem weighted_confocal_weak_poisson_cartesian (a : Cartesian)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m)
    (φ : Cartesian → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyWeightedConfocalPotential a x m *
        ∑ i : Fin 3, fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1)) =
      -(∫ x, max 0 (eshelbyConfocalDeficit a x 0) ^ m * φ x) := by
  let W := eshelbyConfocalWeight a
  let f (x : Cartesian) (s : ℝ) := eshelbyConfocalDeficit a x s
  let K (s : ℝ) (x : Cartesian) := W s * max 0 (f x s) ^ (m + 1)
  let J (s : ℝ) (x : Cartesian) := eshelbyWeightedConfocalClippedDerivative a x m s
  let b (i : Fin 3) : Cartesian := Pi.single i 1
  let L (x : Cartesian) := ∑ i : Fin 3, fderiv ℝ (fderiv ℝ φ) x (b i) (b i)
  let d := 4 * ((m : ℝ) + 1)
  let C := ((m : ℝ) + 1 / 2) * ∑ i, (a i ^ 2)⁻¹
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hd : d ≠ 0 := by unfold d; positivity
  have hW : Measurable W := by
    unfold W eshelbyConfocalWeight
    simp only [Fin.prod_univ_three]
    fun_prop
  have hWI : Integrable W μ := by
    change IntegrableOn (eshelbyConfocalWeight a) (Ioi 0)
    simpa using (eshelby_interior_confocal_quadratic a ha 0).1
  have hW0 (s : ℝ) (hs : 0 < s) : 0 ≤ W s := by
    unfold W eshelbyConfocalWeight
    exact Finset.prod_nonneg fun i _ => mul_nonneg (ha i).le (Real.rpow_nonneg (by positivity) _)
  have hF : Measurable (fun p : ℝ × Cartesian => f p.2 p.1) := by
    unfold f eshelbyConfocalDeficit eshelbyConfocalLevel
    simp only [Fin.sum_univ_three]
    fun_prop
  have hK : Measurable (Function.uncurry K) :=
    (hW.comp measurable_fst).mul ((measurable_const.max hF).pow_const (m + 1))
  have hAE : ∀ᵐ p ∂μ.prod (volume : Measure Cartesian), 0 < p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact Eventually.of_forall fun _ => hs
  have hJ : AEMeasurable (Function.uncurry J) (μ.prod (volume : Measure Cartesian)) := by
    let H (p : ℝ × Cartesian) :=
      -(W p.1 / 2) * (∑ i, (a i ^ 2 + p.1)⁻¹) * f p.2 p.1 ^ m +
      W p.1 * (m : ℝ) * f p.2 p.1 ^ (m - 1) * (∑ i, p.2 i ^ 2 / (a i ^ 2 + p.1) ^ 2)
    have hW' : Measurable (fun p : ℝ × Cartesian => W p.1) := hW.comp measurable_fst
    have hH : Measurable H := by
      unfold H f eshelbyConfocalDeficit eshelbyConfocalLevel
      simp only [Fin.sum_univ_three]
      fun_prop
    have hPos : MeasurableSet {p : ℝ × Cartesian | 0 < f p.2 p.1} :=
      measurableSet_lt measurable_const hF
    have hIte : Measurable (fun p : ℝ × Cartesian => if 0 < f p.2 p.1 then H p else 0) :=
      Measurable.ite hPos hH measurable_const
    refine hIte.aemeasurable.congr ?_
    filter_upwards [hAE] with p hp
    change (if 0 < f p.2 p.1 then H p else 0) = J p.1 p.2
    unfold J eshelbyWeightedConfocalClippedDerivative
    change (if 0 < f p.2 p.1 then H p else 0) =
      if 0 < f p.2 p.1 then deriv (fun t => W t * f p.2 t ^ m) p.1 else 0
    rw [(eshelby_weighted_confocal_parameter_derivative a p.2 ha m p.1 hp.le).deriv]
  have hLc : Continuous L := by
    unfold L
    refine continuous_finsetSum Finset.univ
      (f := fun (i : Fin 3) (x : Cartesian) => fderiv ℝ (fderiv ℝ φ) x (b i) (b i)) ?_
    intro i _
    have hD := (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    exact (hD.clm_apply continuous_const).clm_apply continuous_const
  have hLcs : HasCompactSupport L := by
    apply hφc.mono'
    intro x hx
    by_contra hx'
    have hZero : fderiv ℝ (fderiv ℝ φ) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun hx'' => hx' (tsupport_fderiv_subset ℝ hx''))
    simpa [L, hZero] using Function.mem_support.mp hx
  have hLI : Integrable L := hLc.integrable_of_hasCompactSupport hLcs
  have hφI : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hKL : Integrable (Function.uncurry fun s x => K s x * L x) (μ.prod volume) := by
    have hMajor := hWI.mul_prod hLI.norm
    have hMeas : Measurable (Function.uncurry fun s x => K s x * L x) :=
      hK.mul (hLc.measurable.comp measurable_snd)
    refine hMajor.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hAE] with p hs
    let s := p.1
    let x := p.2
    change ‖K s x * L x‖ ≤ W s * ‖L x‖
    have hf : max 0 (f x s) ≤ 1 := by
      refine max_le zero_le_one ?_
      unfold f eshelbyConfocalDeficit eshelbyConfocalLevel
      apply sub_le_self
      exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity)
    have h0 : 0 ≤ max 0 (f x s) := le_max_left _ _
    have hW' := hW0 s hs
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ K s x from mul_nonneg hW' (pow_nonneg h0 _))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hW' (pow_le_one₀ h0 hf)) (norm_nonneg _)
  have hJφ : Integrable (Function.uncurry fun s x => J s x * φ x) (μ.prod volume) := by
    have hMajor := (hWI.const_mul C).mul_prod hφI.norm
    have hMeas : AEMeasurable (Function.uncurry fun s x => J s x * φ x) (μ.prod volume) :=
      hJ.mul (hφ.continuous.measurable.comp measurable_snd).aemeasurable
    refine hMajor.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hAE] with p hs
    change ‖J p.1 p.2 * φ p.2‖ ≤ (C * W p.1) * ‖φ p.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (eshelby_weighted_confocal_clipped_derivative_bound a p.2 ha m p.1 hs.le) (norm_nonneg _)
  have hKernel (s : ℝ) (hs : 0 < s) :
      (∫ x, K s x * L x) = d * ∫ x, J s x * φ x := by
    let Ω : Set Cartesian := {x | eshelbyConfocalLevel a x s < 1}
    have hΩ : MeasurableSet Ω := by
      unfold Ω eshelbyConfocalLevel
      apply measurableSet_lt _ measurable_const
      simp only [Fin.sum_univ_three]
      fun_prop
    calc
      _ = ∫ x in Ω, d * deriv (fun t => W t * f x t ^ m) s * φ x :=
        eshelby_weighted_confocal_clipped_weak_kernel a ha m hm s hs.le φ hφ
      _ = d * ∫ x in Ω, deriv (fun t => W t * f x t ^ m) s * φ x := by
        simp_rw [mul_assoc, integral_const_mul]
      _ = _ := by
        rw [← integral_indicator hΩ]
        congr 1
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        have hMem : x ∈ Ω ↔ 0 < f x s := by
          change eshelbyConfocalLevel a x s < 1 ↔ 0 < 1 - eshelbyConfocalLevel a x s
          exact sub_pos.symm
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]
          have hp : 0 < eshelbyConfocalDeficit a x s := hMem.mp hx
          simp only [J, eshelbyWeightedConfocalClippedDerivative, ite_eq_left hp]
          rfl
        · rw [indicator_of_notMem hx]
          have hp : ¬0 < eshelbyConfocalDeficit a x s := mt hMem.mpr hx
          simp only [J, eshelbyWeightedConfocalClippedDerivative, ite_eq_right hp, zero_mul]
  change (∫ x, eshelbyWeightedConfocalPotential a x m * L x) = _
  calc
    _ = d⁻¹ * ∫ x, ∫ s, K s x * L x ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change eshelbyWeightedConfocalPotential a x m * L x = d⁻¹ * ∫ s, K s x * L x ∂μ
      rw [(eshelby_weighted_confocal_clipped_representation a x ha m).2]
      change (d⁻¹ * ∫ s, K s x ∂μ) * L x = _
      rw [mul_assoc, integral_mul_const]
    _ = d⁻¹ * ∫ s, (∫ x, K s x * L x) ∂μ := by
      exact congrArg (d⁻¹ * ·) (integral_integral_swap hKL).symm
    _ = d⁻¹ * (d * ∫ s, (∫ x, J s x * φ x) ∂μ) := by
      rw [← integral_const_mul d (fun s : ℝ => ∫ x, J s x * φ x)]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      exact hKernel s hs
    _ = ∫ x, ∫ s, J s x * φ x ∂μ := by
      rw [inv_mul_cancel_left₀ hd, integral_integral_swap hJφ]
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change (∫ s, J s x * φ x ∂μ) = -(max 0 (f x 0) ^ m * φ x)
      have hSource : (∫ s, J s x ∂μ) = -(max 0 (f x 0) ^ m) :=
        (eshelby_weighted_confocal_tail_source a x ha m hm).2
      rw [integral_mul_const, hSource, neg_mul]

/-- The weighted confocal potential has Euclidean weak Laplacian minus its clipped density. -/
theorem eshelby_weighted_confocal_weak_poisson (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyWeightedConfocalPotential a (ofLp x) m * Δ φ x) =
      -(∫ x, max 0 (eshelbyConfocalDeficit a (ofLp x) 0) ^ m * φ x) := by
  classical
  let e : Cartesian ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let E := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hE : MeasurePreserving E (volume : Measure Cartesian) volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hLap (x : Cartesian) :
      Δ φ (e x) = ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ (φ ∘ e)) x (Pi.single i 1) (Pi.single i 1) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let v : Cartesian := Pi.single i 1
    have hBasis : EuclideanSpace.basisFun (Fin 3) ℝ i = e v :=
      EuclideanSpace.basisFun_apply (Fin 3) ℝ i
    change iteratedFDeriv ℝ 2 φ (e x)
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
      fderiv ℝ (fderiv ℝ (φ ∘ e)) x v v
    rw [hBasis, ← show (fun _ : Fin 2 => e v) = ![e v, e v] by
      funext j; fin_cases j <;> rfl]
    have hDer := e.toContinuousLinearMap.iteratedFDeriv_comp_right hφ x (i := 2) (by norm_num)
    have hEval := congrArg (fun D : Cartesian [×2]→L[ℝ] ℝ => D (fun _ => v)) hDer
    simpa only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe] using hEval.symm
  rw [← hE.integral_comp E.measurableEmbedding, ← hE.integral_comp E.measurableEmbedding]
  change (∫ x : Cartesian, eshelbyWeightedConfocalPotential a x m * Δ φ (e x)) =
    -(∫ x : Cartesian, max 0 (eshelbyConfocalDeficit a x 0) ^ m * (φ ∘ e) x)
  simp_rw [hLap]
  exact weighted_confocal_weak_poisson_cartesian a ha m hm (φ ∘ e)
    (hφ.comp e.toContinuousLinearMap.contDiff) (hφc.comp_homeomorph e.toHomeomorph)

end Coelestis.Elasticity
