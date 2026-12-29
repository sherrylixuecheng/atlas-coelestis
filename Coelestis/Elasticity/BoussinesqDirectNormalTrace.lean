import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Coelestis.Elasticity.BoussinesqGaussianSubordination
import Coelestis.Elasticity.HertzGaussianPressureLimit
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# EA-22 · Direct normal and shear traction multiplier traces

The outward normal traction multiplier is (1+kz) exp(-kz), with angular
wavenumber k = 2π‖ξ‖. For positive depth it is integrable against the bounded
Fourier spectrum of an integrable pressure. Its inverse Fourier integral
equals a positive, normalized mixture of Gaussian pressure regularizations.
At each positive Gaussian width parameter in the mixture, the regularized
pressure tends to the supplied pressure as depth tends to zero. Bounded
domination under the mixture proves the direct trace, without interchanging
the depth limit with a pressure-regularization limit.

The shear multiplier uses a signed Gaussian mixture with zero limiting mass.
Identification with derivatives of the vector displacement is in
`BoussinesqSynthesizedTraction`.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology Convolution

namespace Coelestis.Elasticity

/-- Positive-depth outward normal traction synthesized from the elastic multiplier. -/
noncomputable def boussinesqNormalTractionMultiplier (p : ℂ → ℝ) (x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 (fun y => Complex.ofReal (p y)) ξ *
    Complex.ofReal ((1 + 2 * π * ‖ξ‖ * z) * exp (-(2 * π * ‖ξ‖ * z)))

private lemma gaussian_pressure_inverse_synthesis {p : ℂ → ℝ} (hp : Continuous p)
    (hpInt : Integrable p) {M c : ℝ} (hc : 0 < c)
    (hBounds : ∀ y, 0 ≤ p y ∧ p y ≤ M) (x : ℂ) :
    (∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 (fun y => Complex.ofReal (p y)) ξ *
      Complex.ofReal (exp (-‖ξ‖ ^ 2 / c))) =
      Complex.ofReal (hertzGaussianPressure c p x) := by
  let G := hertzPressureGaussian c
  let q := hertzGaussianPressure c p
  have hGInt : Integrable G := Integrable.of_integral_ne_zero
    ((hertz_gaussian_mass hc).trans_ne one_ne_zero)
  have hProps := hertz_gaussian_pressure_properties hp.measurable hpInt hc hBounds
  have hCont : Continuous q := by
    unfold q hertzGaussianPressure
    apply continuous_of_dominated (bound := fun y => M * G y)
    · intro x
      unfold hertzPressureGaussian
      fun_prop
    · intro x
      exact ae_of_all _ fun y => by
        have hg : 0 ≤ G y := by unfold G hertzPressureGaussian; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hg (hBounds (x - y)).1)]
        nlinarith only [mul_le_mul_of_nonneg_left (hBounds (x - y)).2 hg]
    · exact hGInt.const_mul _
    · exact ae_of_all _ fun y => continuous_const.mul (hp.comp (continuous_id.sub continuous_const))
  have hcInt : Integrable (fun y => Complex.ofReal (q y)) := hProps.2.1.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hCont.measurable).aestronglyMeasurable
    (ae_of_all _ fun y => by simp only [Complex.norm_real, q, le_refl])
  have hInv := congrFun ((Complex.continuous_ofReal.comp hCont).fourierInv_fourier_eq
    hcInt hProps.2.2.2.2.1) x
  rw [Real.fourierInv_eq] at hInv
  simp only [Function.comp_apply] at hInv
  change _ = Complex.ofReal (q x)
  rw [← hInv]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    change _ = Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 (fun y => Complex.ofReal (hertzGaussianPressure c p y)) ξ
    rw [hProps.2.2.2.2.2, show ⟪ξ, x⟫_ℝ = ⟪x, ξ⟫_ℝ from real_inner_comm _ _,
      Circle.smul_def, smul_eq_mul]
    ring

set_option maxHeartbeats 700000 in
/-- Absolute integrability of the positive-depth normal spectral weight on the plane. -/
theorem boussinesq_planar_normal_weight_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun ξ : ℂ => (1 + d * ‖ξ‖) * exp (-(d * ‖ξ‖))) := by
  refine (integrable_fun_norm_addHaar (f := fun t : ℝ => (1 + d * t) * exp (-(d * t)))
    (volume : Measure ℂ)).mpr ?_
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have hPower (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun t : ℝ => t ^ s * exp (-(d * t))) (Ioi 0) := by
    simpa [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s) (b := d) hs zero_lt_one hd)
  have hOne : IntegrableOn (fun t : ℝ => t * exp (-(d * t))) (Ioi 0) := by
    simpa only [Real.rpow_one] using hPower 1 (by norm_num)
  have hTwo : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-(d * t))) (Ioi 0) := by
    simpa only [Real.rpow_ofNat] using hPower 2 (by norm_num)
  refine (hOne.add (hTwo.const_mul d)).congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [Pi.add_apply, smul_eq_mul, mul_comm t d]
  ring

private lemma normal_traction_gaussian_mixture {p : ℂ → ℝ} (hp : Continuous p)
    (hpInt : Integrable p) {M z : ℝ} (hz : 0 < z)
    (hBounds : ∀ y, 0 ≤ p y ∧ p y ≤ M) (x : ℂ) :
    boussinesqNormalTractionMultiplier p x z =
      Complex.ofReal (4 / √π * ∫ t : ℝ in Ioi 0,
        (t ^ 2 * exp (-t ^ 2)) * hertzGaussianPressure (t ^ 2 / (π ^ 2 * z ^ 2)) p x) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  let P := 𝓕 pc
  let H := fun ξ : ℂ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ)
  let d := 2 * π * z
  let w := fun t : ℝ => t ^ 2 * exp (-t ^ 2)
  let G := fun t : ℝ => t ^ 2 / (π ^ 2 * z ^ 2)
  let Q := fun (t : ℝ) (ξ : ℂ) => exp (-‖ξ‖ ^ 2 / G t)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let B (t : ℝ) (ξ : ℂ) := Complex.ofReal (w t * Q t ξ) * (H ξ * P ξ)
  let C := ∫ y : ℂ, ‖pc y‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hpc : Integrable pc := hpInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hp.measurable).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hP : Measurable P := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hpc).measurable
  have hH : Measurable H := (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id))).measurable
  have hH₁ (ξ : ℂ) : ‖H ξ‖ = 1 := Circle.norm_coe _
  have hJoint : AEStronglyMeasurable (Function.uncurry B) (ν.prod (volume : Measure ℂ)) := by
    unfold Function.uncurry B w Q G
    fun_prop
  have hW : Integrable w ν := by
    simpa [w, ν, IntegrableOn, Real.rpow_ofNat] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := 2) (by norm_num))
  have hNorm (t : ℝ) (ξ : ℂ) : ‖B t ξ‖ = w t * Q t ξ * ‖P ξ‖ := by
    unfold B
    rw [norm_mul, norm_mul, hH₁, one_mul, Complex.norm_of_nonneg (by unfold w Q; positivity)]
  have hMix (ξ : ℂ) :
      (∫ t, w t * Q t ξ ∂ν) = √π / 4 * ((1 + d * ‖ξ‖) * exp (-(d * ‖ξ‖))) := by
    have hKernel : (∫ t, w t * Q t ξ ∂ν) = ∫ t : ℝ in Ioi 0,
        t ^ 2 * exp (-t ^ 2 - (π * z * ‖ξ‖) ^ 2 / t ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      dsimp only [w, Q, G]
      rw [mul_assoc, ← exp_add]
      congr 2
      field_simp [pi_ne_zero, hz.ne', ht0.ne'] <;> ring
    rw [hKernel, boussinesq_subordination_second_moment (by positivity : 0 ≤ π * z * ‖ξ‖)]
    rw [show 2 * (π * z * ‖ξ‖) = d * ‖ξ‖ by unfold d; ring]
    ring
  have hBInt : Integrable (Function.uncurry B) (ν.prod (volume : Measure ℂ)) := by
    apply (integrable_prod_iff' hJoint).mpr
    constructor
    · exact ae_of_all _ fun ξ => ((hW.mul_const ‖P ξ‖).mono'
        (by unfold B w Q G; fun_prop) (ae_of_all _ fun t => by
          change ‖B t ξ‖ ≤ _
          rw [hNorm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by unfold w; positivity)
              (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by unfold G; positivity)))) (norm_nonneg _)))
    · dsimp only [Function.uncurry]
      simp_rw [hNorm, integral_mul_const, hMix]
      apply ((boussinesq_planar_normal_weight_integrable (show 0 < d by unfold d; positivity)).const_mul
        (√π / 4 * C)).mono' (by fun_prop)
      exact ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]
        have h := mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm pc ξ)
          (show 0 ≤ √π / 4 * ((1 + d * ‖ξ‖) * exp (-(d * ‖ξ‖))) by unfold d; positivity)
        convert h using 1 <;> ring
  have hInner (t : ℝ) (ht : 0 < t) : (∫ ξ : ℂ, B t ξ) =
      Complex.ofReal (w t * hertzGaussianPressure (G t) p x) := by
    unfold B
    simp_rw [Complex.ofReal_mul, mul_assoc]
    rw [integral_const_mul]
    rw [Complex.ofReal_mul]
    congr 1
    have h := gaussian_pressure_inverse_synthesis hp hpInt (show 0 < G t by unfold G; positivity) hBounds x
    simpa only [Q, H, P, pc, mul_comm] using h
  have hSwap := (integral_integral_swap (f := B) hBInt).symm
  have hNormPi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  calc
    boussinesqNormalTractionMultiplier p x z =
        (Complex.ofReal (4 / √π)) * ∫ ξ : ℂ, ∫ t, B t ξ ∂ν := by
      unfold boussinesqNormalTractionMultiplier
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        dsimp only [B]
        rw [integral_mul_const, integral_complex_ofReal, hMix]
        change H ξ * P ξ * Complex.ofReal ((1 + 2 * π * ‖ξ‖ * z) * exp (-(2 * π * ‖ξ‖ * z))) =
          Complex.ofReal (4 / √π) * (Complex.ofReal (√π / 4 * ((1 + d * ‖ξ‖) * exp (-(d * ‖ξ‖)))) *
          (H ξ * P ξ))
        have hh : (4 / √π) * (√π / 4 * ((1 + d * ‖ξ‖) * exp (-(d * ‖ξ‖)))) =
            (1 + 2 * π * ‖ξ‖ * z) * exp (-(2 * π * ‖ξ‖ * z)) := by
          have hk : d * ‖ξ‖ = 2 * π * ‖ξ‖ * z := by unfold d; ring
          rw [hk]
          field_simp [hNormPi] <;> ring
        rw [← mul_assoc, ← Complex.ofReal_mul, hh]
        ring
    _ = Complex.ofReal (4 / √π) * ∫ t, (∫ ξ : ℂ, B t ξ) ∂ν := by rw [hSwap]
    _ = _ := by
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact hInner t ht

/-- Direct positive-depth trace of the synthesized normal traction multiplier. -/
theorem boussinesq_normal_traction_multiplier_trace {p : ℂ → ℝ}
    (hp : Continuous p) (hpInt : Integrable p) {M : ℝ}
    (hBounds : ∀ y, 0 ≤ p y ∧ p y ≤ M) (x : ℂ) :
    Tendsto (boussinesqNormalTractionMultiplier p x) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.ofReal (p x))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let w := fun t : ℝ => t ^ 2 * exp (-t ^ 2)
  let c := fun (z t : ℝ) => t ^ 2 / (π ^ 2 * z ^ 2)
  let F := fun (z t : ℝ) => w t * hertzGaussianPressure (c z t) p x
  have hW : Integrable w ν := by
    simpa [w, ν, IntegrableOn, Real.rpow_ofNat] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := 2) (by norm_num))
  have hWmass : (∫ t, w t ∂ν) = √π / 4 := by
    simpa [w, ν] using boussinesq_subordination_second_moment (b := 0) (by norm_num)
  have hFMeas (z : ℝ) : Measurable (F z) := by
    have hp' : Measurable p := hp.measurable
    have hWMeas : Measurable w := by unfold w; fun_prop
    have hJoint : Measurable (fun q : ℝ × ℂ => hertzPressureGaussian (c z q.1) q.2 * p (x - q.2)) := by
      unfold c hertzPressureGaussian
      fun_prop
    exact hWMeas.mul hJoint.stronglyMeasurable.integral_prod_right'.measurable
  have hBound : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂ν, ‖F z t‖ ≤ M * w t := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hz0 : 0 < z := hz
    have ht0 : 0 < t := ht
    have hc : 0 < c z t := by unfold c; positivity
    have hBoundsQ := (hertz_gaussian_pressure_properties hp.measurable hpInt hc hBounds).2.2.2.1 x
    have hw : 0 ≤ w t := by unfold w; positivity
    rw [show ‖F z t‖ = w t * hertzGaussianPressure (c z t) p x from
      Real.norm_of_nonneg (mul_nonneg hw hBoundsQ.1), mul_comm M]
    exact mul_le_mul_of_nonneg_left hBoundsQ.2 hw
  have hLim : ∀ᵐ t ∂ν, Tendsto (fun z => F z t) (𝓝[>] (0 : ℝ)) (𝓝 (w t * p x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hzInv : Tendsto (fun z : ℝ => z⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hScale :
        Tendsto (fun z : ℝ => (t ^ 2 / π ^ 2) * (z⁻¹) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hzInv).const_mul_atTop (by positivity)
    have hC : Tendsto (fun z => c z t) (𝓝[>] (0 : ℝ)) atTop := by
      apply hScale.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : 0 < z := hz
      unfold c
      field_simp [pi_ne_zero, hz0.ne'] <;> ring
    exact ((hertz_gaussian_pressure_pointwise_limit hp hpInt x).comp hC).const_mul (w t)
  have hIntegral := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (fun t => M * w t) (Eventually.of_forall fun z => (hFMeas z).aestronglyMeasurable)
    hBound (hW.const_mul M) hLim
  have hReal := hIntegral.const_mul (4 / √π)
  rw [integral_mul_const, hWmass,
    show 4 / √π * (√π / 4 * p x) = p x by
      field_simp [(sqrt_pos.mpr pi_pos).ne'] <;> ring] at hReal
  apply ((Complex.continuous_ofReal.tendsto (p x)).comp hReal).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (normal_traction_gaussian_mixture hp hpInt hz hBounds x).symm

set_option maxHeartbeats 700000 in
private lemma planar_gaussian_first_moment_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : ℂ => ‖y‖ * exp (-d * ‖y‖ ^ 2)) := by
  refine (integrable_fun_norm_addHaar (f := fun t : ℝ => t * exp (-d * t ^ 2))
    (volume : Measure ℂ)).mpr ?_
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := d) hd (s := 2) (by norm_num)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_ofNat, smul_eq_mul]
  ring

private lemma signed_gaussian_integrable (v : ℂ) :
    Integrable (fun y : ℂ => ⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) := by
  have h := planar_gaussian_first_moment_integrable (d := 1) zero_lt_one
  refine (h.const_mul ‖v‖).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le, neg_one_mul]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (exp_pos _).le).trans_eq (by ring)

/-- The signed Gaussian mixture used for the shear channel has zero positive-depth
trace. The inner weight has zero mass by reflection, and the outer weight is
integrable. This is a physical-space approximate-identity statement. -/
theorem boussinesq_signed_gaussian_trace {p : ℂ → ℝ} (hp : Continuous p)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, |p y| ≤ M) (v x : ℂ) :
    Tendsto (fun z : ℝ => ∫ t : ℝ in Ioi 0, t * exp (-t ^ 2) *
      ∫ y : ℂ, (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) * p (x - (z / t) • y))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by

  let G (y : ℂ) := ⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)
  let f (z t : ℝ) (y : ℂ) := G y * p (x - (z / t) • y)
  let w (t : ℝ) := t * exp (-t ^ 2)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hG : Integrable G := signed_gaussian_integrable v
  have hMass : (∫ y : ℂ, G y) = 0 := by
    have h := integral_neg_eq_self G (volume : Measure ℂ)
    have hOdd (y : ℂ) : G (-y) = -G y := by
      simp only [G, inner_neg_right, norm_neg, neg_mul]
    simp_rw [hOdd, integral_neg] at h
    linarith
  have hFBound (z t : ℝ) (y : ℂ) : ‖f z t y‖ ≤ M * ‖G y‖ := by
    unfold f
    rw [norm_mul, Real.norm_eq_abs (p _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
  have hInner (t : ℝ) :
      Tendsto (fun z : ℝ => ∫ y : ℂ, f z t y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ)) (F := fun z y => f z t y) (f := fun y => G y * p x) (fun y => M * ‖G y‖)
      (Eventually.of_forall fun z => by unfold f G; fun_prop)
      (Eventually.of_forall fun z => ae_of_all _ (hFBound z t))
      (hG.norm.const_mul M)
      (ae_of_all _ fun y => by
        have hCont : Continuous (fun z : ℝ => f z t y) := by unfold f; fun_prop
        have hAt := (hCont.continuousAt (x := (0 : ℝ))).continuousWithinAt
          (s := Ioi (0 : ℝ))
        simpa only [f, zero_div, zero_smul, sub_zero] using hAt.tendsto)
    simpa only [integral_mul_const, hMass, zero_mul] using h
  let C := ∫ y : ℂ, M * ‖G y‖
  have hW : Integrable w ν := by
    simpa [w, ν, IntegrableOn, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (s := 1) (by norm_num) (by norm_num))
  have hOuterMeas (z : ℝ) : Measurable (fun t => w t * ∫ y : ℂ, f z t y) := by
    have hJ : Measurable (fun a : ℝ × ℂ => f z a.1 a.2) := by unfold f G; fun_prop
    exact (by unfold w; fun_prop : Measurable w).mul hJ.stronglyMeasurable.integral_prod_right'.measurable
  have hOuterBound : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂ν,
      ‖w t * ∫ y : ℂ, f z t y‖ ≤ C * w t := by
    refine Eventually.of_forall fun z => ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hw : 0 ≤ w t := mul_nonneg (show 0 < t from ht).le (exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hw, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le (hG.norm.const_mul M) (ae_of_all _ (hFBound z t))) hw
  have hOuterLimit : ∀ᵐ t ∂ν,
      Tendsto (fun z : ℝ => w t * ∫ y : ℂ, f z t y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    ae_of_all _ fun t => by simpa only [mul_zero] using (hInner t).const_mul (w t)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (fun t => C * w t) (Eventually.of_forall fun z => (hOuterMeas z).aestronglyMeasurable)
    hOuterBound (hW.const_mul C) hOuterLimit
  simpa only [ν, f, G, w, integral_zero] using h

set_option maxHeartbeats 700000 in
/-- The exact Fourier factor of the signed Gaussian used in the shear approximation. -/
theorem boussinesq_signed_gaussian_fourier (v ξ : ℂ) :
    𝓕 (fun y : ℂ => Complex.ofReal (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2))) ξ =
      -Complex.I * Complex.ofReal (π ^ 2 * ⟪v, ξ⟫_ℝ * exp (-(π ^ 2) * ‖ξ‖ ^ 2)) := by

  let G (y : ℂ) : ℂ := Complex.ofReal (exp (-‖y‖ ^ 2))
  let J (y : ℂ) : ℂ := Complex.ofReal (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2))
  let c : ℂ := -(2 * π * Complex.I)
  have hGInt : Integrable G := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (b := 1) (by norm_num) 0 0
    simpa [G, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow] using h
  have hWeighted : Integrable (fun y : ℂ => ‖y‖ * ‖G y‖) := by
    have hRadial := planar_gaussian_first_moment_integrable (d := 1) zero_lt_one
    simpa only [G, Complex.norm_of_nonneg (exp_pos _).le, neg_one_mul] using hRadial
  have hGhat : 𝓕 G = fun y : ℂ => Complex.ofReal (π * exp (-(π ^ 2) * ‖y‖ ^ 2)) := by
    funext y
    have h := fourier_gaussian_innerProductSpace (b := (1 : ℂ)) (by norm_num) y
    simpa [G, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.finrank_real_complex] using h
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  have hSM : Integrable (VectorFourier.fourierSMulRight L G) := by
    refine (hWeighted.const_mul (2 * π * ‖L‖)).mono'
      (hGInt.aestronglyMeasurable.fourierSMulRight (L := L)) ?_
    exact ae_of_all _ fun y => by
      simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L G y
  have hPath : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hFDeriv := Real.hasFDerivAt_fourier hGInt hWeighted ξ
  have hFormula := (hFDeriv.comp_hasDerivAt_of_eq (0 : ℝ) hPath (by simp)).deriv
  change deriv (fun t : ℝ => 𝓕 G (ξ + t • v)) 0 =
    𝓕 (VectorFourier.fourierSMulRight L G) ξ v at hFormula
  rw [Real.fourier_continuousLinearMap_apply hSM] at hFormula
  have hMoment : (fun y : ℂ => VectorFourier.fourierSMulRight L G y v) = c • J := by
    funext y
    change c • (⟪y, v⟫_ℝ • G y) = c • J y
    simp only [real_inner_comm y v, Complex.real_smul, G, J, Complex.ofReal_mul]
  rw [hMoment] at hFormula
  change _ = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) (c • J) ξ at hFormula
  rw [VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, smul_eq_mul] at hFormula
  change _ = c * 𝓕 J ξ at hFormula
  have hre : HasDerivAt (fun t : ℝ => ξ.re + v.re * t) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v.re).const_add ξ.re
  have him : HasDerivAt (fun t : ℝ => ξ.im + v.im * t) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v.im).const_add ξ.im
  have hNorm : HasDerivAt (fun t : ℝ => ‖ξ + t • v‖ ^ 2) (2 * ⟪v, ξ⟫_ℝ) 0 := by
    convert (hre.pow 2).add (him.pow 2) using 1
    · funext t
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im]
      ring
    · rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply, Complex.mul_re]
      ring
  have hDerivReal := ((hNorm.const_mul (-(π ^ 2))).exp).const_mul π
  have hDerivC := hDerivReal.ofReal_comp
  have hFormula' : deriv (fun t : ℝ => 𝓕 G (ξ + t • v)) 0 =
      Complex.ofReal (π * (exp (-(π ^ 2) * ‖ξ‖ ^ 2) * (-(π ^ 2) * (2 * ⟪v, ξ⟫_ℝ)))) := by
    simpa only [hGhat, zero_smul, add_zero] using hDerivC.deriv
  rw [hFormula'] at hFormula
  have hc : c ≠ 0 := by
    unfold c
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
  apply mul_left_cancel₀ hc
  change c * 𝓕 J ξ = _
  rw [← hFormula]
  unfold c
  push_cast
  ring_nf
  simp only [Complex.I_sq, mul_neg, neg_mul]
  ring

/-- The signed Gaussian average has its explicitly scaled shear Fourier factor. -/
theorem boussinesq_signed_gaussian_convolution_fourier {p : ℂ → ℝ}
    (hp : Measurable p) (hpInt : Integrable p) {r : ℝ} (hr : 0 < r) (v ξ : ℂ) :
    let q := fun x : ℂ => Complex.ofReal
      (∫ y : ℂ, (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) * p (x - r⁻¹ • y))
    Integrable q ∧
      𝓕 q ξ = -Complex.I * Complex.ofReal
        (π ^ 2 * ⟪v, r⁻¹ • ξ⟫_ℝ * exp (-(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2)) *
        𝓕 (fun y => Complex.ofReal (p y)) ξ := by

  let pc := fun y : ℂ => Complex.ofReal (p y)
  let J (y : ℂ) := Complex.ofReal (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2))
  let A : ℂ := Complex.ofReal (r ^ 2)
  let Jr (y : ℂ) := A * J (r • y)
  have hP : Integrable pc := hpInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hJ : Integrable J := (signed_gaussian_integrable v).norm.mono'
    (by unfold J; fun_prop) (ae_of_all _ fun y => by
      change ‖Complex.ofReal (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2))‖ ≤
        ‖⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)‖
      rw [Complex.norm_real])
  have hJr : Integrable Jr := (hJ.comp_smul hr.ne').const_mul A
  have hScaleCancel (w : ℂ) :
      A * ((r ^ 2)⁻¹ • w : ℂ) = w := by
    unfold A
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hr.ne')
  have hConvolution :
      (fun x : ℂ => Complex.ofReal
        (∫ y : ℂ, (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) * p (x - r⁻¹ • y))) =
        Jr ⋆[ContinuousLinearMap.mul ℂ ℂ] pc := by
    funext x
    let F (y : ℂ) := J y * pc (x - r⁻¹ • y)
    have hSub := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) F r (hR := hr.le)
    rw [Complex.finrank_real_complex] at hSub
    have hScaled : (∫ y, J (r • y) * pc (x - y)) = (r ^ 2)⁻¹ • ∫ y, F y := by
      simpa only [F, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hSub
    rw [convolution_def]
    unfold Jr
    simp_rw [ContinuousLinearMap.mul_apply', mul_assoc]
    rw [integral_const_mul, hScaled, hScaleCancel, ← integral_complex_ofReal]
    simp only [F, J, pc, Complex.ofReal_mul, mul_assoc]
  have hSpectrum : 𝓕 Jr ξ = 𝓕 J (r⁻¹ • ξ) := by
    let K (y : ℂ) := (Real.fourierChar (-⟪y, r⁻¹ • ξ⟫_ℝ) : ℂ) * J y
    have hK (y : ℂ) : K (r • y) = (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * J (r • y) := by
      unfold K
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [Real.fourier_eq, Real.fourier_eq]
    simp only [Circle.smul_def, smul_eq_mul, Jr]
    simp_rw [mul_left_comm _ A, ← hK]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume K r (hR := hr.le),
      Complex.finrank_real_complex, hScaleCancel]
  dsimp only
  rw [hConvolution]
  refine ⟨hJr.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hP, ?_⟩
  rw [Real.fourier_mul_convolution_eq hJr hP, hSpectrum, boussinesq_signed_gaussian_fourier]

/-- The positive-depth Cauchy shear multiplier in horizontal direction v. -/
noncomputable def boussinesqShearTractionMultiplier (p : ℂ → ℝ) (v x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 (fun y => Complex.ofReal (p y)) ξ *
    (Complex.I * Complex.ofReal (2 * π * z * ⟪v, ξ⟫_ℝ * exp (-(2 * π * z * ‖ξ‖))))

private lemma signed_gaussian_inverse_synthesis {p : ℂ → ℝ} (hp : Continuous p)
    (hpInt : Integrable p) {M r : ℝ} (hr : 0 < r)
    (hBound : ∀ y, |p y| ≤ M) (v x : ℂ) :
    (∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) *
      (-Complex.I * Complex.ofReal
        (π ^ 2 * ⟪v, r⁻¹ • ξ⟫_ℝ * exp (-(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2)) *
        𝓕 (fun y => Complex.ofReal (p y)) ξ)) =
      Complex.ofReal (∫ y : ℂ, (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) * p (x - r⁻¹ • y)) := by
  let G (y : ℂ) := ⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)
  let q (x : ℂ) := Complex.ofReal (∫ y : ℂ, G y * p (x - r⁻¹ • y))
  let pc (y : ℂ) := Complex.ofReal (p y)
  let C := ∫ y : ℂ, ‖pc y‖
  let d := π ^ 2 * r⁻¹ ^ 2
  have hG : Integrable G := signed_gaussian_integrable v
  have hCont : Continuous q := by
    apply Complex.continuous_ofReal.comp
    apply continuous_of_dominated (bound := fun y => M * ‖G y‖)
    · intro x
      unfold G
      fun_prop
    · intro x
      exact ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs (p _), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
    · exact hG.norm.const_mul M
    · exact ae_of_all _ fun y => continuous_const.mul (hp.comp (continuous_id.sub continuous_const))
  have hq (ξ : ℂ) := boussinesq_signed_gaussian_convolution_fourier hp.measurable hpInt hr v ξ
  have hpc : Integrable pc := hpInt.norm.mono' (by unfold pc; fun_prop)
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hPd : Measurable (𝓕 pc) := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hpc).measurable
  have hd : 0 < d := by unfold d; positivity
  have hqFourier : Integrable (𝓕 q) := by
    have hEq (ξ : ℂ) : 𝓕 q ξ = -Complex.I * Complex.ofReal
        (π ^ 2 * ⟪v, r⁻¹ • ξ⟫_ℝ * exp (-(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2)) * 𝓕 pc ξ := (hq ξ).2
    have hFun : 𝓕 q = fun ξ => -Complex.I * Complex.ofReal
        (π ^ 2 * ⟪v, r⁻¹ • ξ⟫_ℝ * exp (-(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2)) * 𝓕 pc ξ := funext hEq
    rw [hFun]
    refine ((planar_gaussian_first_moment_integrable hd).const_mul
      (π ^ 2 * r⁻¹ * ‖v‖ * C)).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    have hR : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg π), abs_of_pos (exp_pos _),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
    rw [show -(π ^ 2) * (r⁻¹ * ‖ξ‖) ^ 2 = -d * ‖ξ‖ ^ 2 by unfold d; ring]
    calc
      _ ≤ (π ^ 2 * (‖v‖ * (r⁻¹ * ‖ξ‖)) * exp (-d * ‖ξ‖ ^ 2)) * C := by
        apply mul_le_mul _ (Real.norm_fourier_le_integral_norm pc ξ) (norm_nonneg _) ?_
        · gcongr
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR] using
            abs_real_inner_le_norm v (r⁻¹ • ξ)
        · positivity
      _ = _ := by ring
  have hInv := congrFun (hCont.fourierInv_fourier_eq (hq 0).1 hqFourier) x
  rw [Real.fourierInv_eq] at hInv
  change (∫ ξ : ℂ, _) = q x
  rw [← hInv]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    change _ = Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 q ξ
    rw [show ⟪ξ, x⟫_ℝ = ⟪x, ξ⟫_ℝ from real_inner_comm _ _, Circle.smul_def, smul_eq_mul, (hq ξ).2]

set_option maxHeartbeats 700000 in
private lemma shear_traction_gaussian_mixture {p : ℂ → ℝ} (hp : Continuous p)
    (hpInt : Integrable p) {M z : ℝ} (hz : 0 < z)
    (hBound : ∀ y, |p y| ≤ M) (v x : ℂ) :
    boussinesqShearTractionMultiplier p v x z =
      Complex.ofReal ((-4 / (π * √π)) * ∫ t : ℝ in Ioi 0, t * exp (-t ^ 2) *
        ∫ y : ℂ, (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) * p (x - (z / t) • y)) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  let P := 𝓕 pc
  let H := fun ξ : ℂ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ)
  let d := 2 * π * z
  let S := fun ξ : ℂ => H ξ * P ξ * (Complex.I * Complex.ofReal (d * ⟪v, ξ⟫_ℝ))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let W := fun (t : ℝ) (ξ : ℂ) => exp (-t ^ 2 - (π * z * ‖ξ‖) ^ 2 / t ^ 2)
  let B := fun (t : ℝ) (ξ : ℂ) => Complex.ofReal (W t ξ) * S ξ
  let C := ∫ y : ℂ, ‖pc y‖
  have hd : 0 < d := by unfold d; positivity
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hpc : Integrable pc := hpInt.norm.mono' (by unfold pc; fun_prop)
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hP : Measurable P := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hpc).measurable
  have hH : Measurable H := (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id))).measurable
  have hS : Measurable S := by unfold S; fun_prop
  have hSBound (ξ : ℂ) : ‖S ξ‖ ≤ C * ‖v‖ * (d * ‖ξ‖) := by
    unfold S
    rw [norm_mul, norm_mul, norm_mul, show ‖H ξ‖ = 1 from Circle.norm_coe _, one_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hd]
    calc
      _ ≤ C * (d * (‖v‖ * ‖ξ‖)) :=
        mul_le_mul (Real.norm_fourier_le_integral_norm pc ξ)
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v ξ) hd.le) (by positivity) hC
      _ = _ := by ring
  have hJoint : AEStronglyMeasurable (Function.uncurry B) (ν.prod (volume : Measure ℂ)) := by
    change AEStronglyMeasurable (fun a : ℝ × ℂ => Complex.ofReal (W a.1 a.2) * S a.2)
      (ν.prod volume)
    have hW : Measurable (fun a : ℝ × ℂ => W a.1 a.2) := by unfold W; fun_prop
    exact ((Complex.continuous_ofReal.measurable.comp hW).mul
      (hS.comp measurable_snd)).aestronglyMeasurable
  have hGauss : Integrable (fun t : ℝ => exp (-t ^ 2)) ν := by
    simpa [ν, IntegrableOn] using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).integrableOn
      (s := Ioi (0 : ℝ))
  have hMix (ξ : ℂ) : (∫ t, W t ξ ∂ν) = √π / 2 * exp (-(d * ‖ξ‖)) := by
    have h := boussinesq_subordination_integral (a := 1) (b := π * z * ‖ξ‖)
      zero_lt_one (by positivity)
    simpa [ν, W, d, mul_assoc] using h
  have hNorm (t : ℝ) (ξ : ℂ) : ‖B t ξ‖ = W t ξ * ‖S ξ‖ := by
    unfold B
    rw [norm_mul, Complex.norm_of_nonneg (by unfold W; positivity)]
  have hBInt : Integrable (Function.uncurry B) (ν.prod (volume : Measure ℂ)) := by
    apply (integrable_prod_iff' hJoint).mpr
    constructor
    · exact ae_of_all _ fun ξ => ((hGauss.mul_const ‖S ξ‖).mono'
        (by unfold B W; fun_prop) (ae_of_all _ fun t => by
          change ‖B t ξ‖ ≤ _
          rw [hNorm]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact exp_le_exp.mpr (sub_le_self _ (by positivity))))
    · dsimp only [Function.uncurry]
      simp_rw [hNorm, integral_mul_const, hMix]
      refine ((boussinesq_planar_normal_weight_integrable hd).const_mul
        (√π / 2 * (C * ‖v‖))).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ √π / 2 * exp (-(d * ‖ξ‖)) * (C * ‖v‖ * (d * ‖ξ‖)) := by
          gcongr
          exact hSBound ξ
        _ ≤ _ := by
          nlinarith only [mul_nonneg (by positivity : 0 ≤ √π / 2 * (C * ‖v‖))
            (exp_pos (-(d * ‖ξ‖))).le]
  have hInner (t : ℝ) (ht : 0 < t) :
      (∫ ξ : ℂ, B t ξ) = Complex.ofReal ((-2 / π) * (t * exp (-t ^ 2)) *
        ∫ y : ℂ, (⟪v, y⟫_ℝ * exp (-‖y‖ ^ 2)) * p (x - (z / t) • y)) := by
    let r := t / z
    have hr : 0 < r := div_pos ht hz
    have hInv := signed_gaussian_inverse_synthesis hp hpInt hr hBound v x
    have hInvScale : r⁻¹ = z / t := by unfold r; exact inv_div _ _
    rw [← hInvScale, Complex.ofReal_mul, ← hInv, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    have hR : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    have hE : -(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2 = -(π * z * ‖ξ‖) ^ 2 / t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hInvScale]
      field_simp
      <;> ring
    have hCoef : (-2 / π) * t * (π ^ 2 * r⁻¹) = -d := by
      rw [hInvScale]
      unfold d
      field_simp [pi_ne_zero, ht.ne']
      <;> ring
    have hB : Complex.ofReal ((-2 / π) * (t * exp (-t ^ 2))) *
          (-Complex.I * Complex.ofReal
            (π ^ 2 * ⟪r⁻¹ • v, ξ⟫_ℝ * exp (-(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2))) =
        Complex.ofReal (W t ξ) * (Complex.I * Complex.ofReal (d * ⟪v, ξ⟫_ℝ)) := by
      let q := (π * z * ‖ξ‖) ^ 2 / t ^ 2
      have hArg : -(π ^ 2) * ‖r⁻¹ • ξ‖ ^ 2 = -q := by
        simpa only [q, neg_div] using hE
      rw [real_inner_smul_left, hArg]
      have hProduct :
          ((-2 / π) * (t * exp (-t ^ 2))) * (π ^ 2 * (r⁻¹ * ⟪v, ξ⟫_ℝ) * exp (-q)) =
            -(W t ξ * (d * ⟪v, ξ⟫_ℝ)) := by
        calc
          _ = ((-2 / π) * t * (π ^ 2 * r⁻¹)) *
              (⟪v, ξ⟫_ℝ * exp (-t ^ 2) * exp (-q)) := by ring
          _ = _ := by
            rw [hCoef]
            change _ = -(exp (-t ^ 2 - q) * (d * ⟪v, ξ⟫_ℝ))
            rw [sub_eq_add_neg, exp_add]
            ring
      have hProductC := congrArg Complex.ofReal hProduct
      push_cast at hProductC ⊢
      linear_combination -Complex.I * hProductC
    rw [real_inner_smul_left, ← real_inner_smul_right] at hB
    unfold B S H P
    linear_combination -(Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 pc ξ * hB
  have hSqrt : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  calc
    boussinesqShearTractionMultiplier p v x z =
        Complex.ofReal (2 / √π) * ∫ ξ : ℂ, ∫ t, B t ξ ∂ν := by
      unfold boussinesqShearTractionMultiplier
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        dsimp only [B]
        rw [integral_mul_const, integral_complex_ofReal, hMix]
        rw [← mul_assoc (Complex.ofReal (2 / √π)) _ (S ξ), ← Complex.ofReal_mul]
        have hCancel : 2 / √π * (√π / 2 * exp (-(d * ‖ξ‖))) = exp (-(d * ‖ξ‖)) := by
          field_simp [hSqrt]
          <;> ring
        rw [hCancel]
        unfold S H P d
        push_cast
        ring
    _ = Complex.ofReal (2 / √π) * ∫ t, (∫ ξ : ℂ, B t ξ) ∂ν := by
      rw [(integral_integral_swap (f := B) hBInt).symm]
    _ = _ := by
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [hInner t ht]
      push_cast
      field_simp [pi_ne_zero, hSqrt]
      <;> ring

/-- Direct shear trace for a continuous bounded integrable pressure. The
positive-depth multiplier is the Fourier transform of a signed Gaussian
mixture whose total mass is zero. -/
theorem boussinesq_shear_traction_multiplier_trace {p : ℂ → ℝ}
    (hp : Continuous p) (hpInt : Integrable p) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ y, |p y| ≤ M) (v x : ℂ) :
    Tendsto (fun z => boussinesqShearTractionMultiplier p v x z)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (boussinesq_signed_gaussian_trace hp hM hBound v x).const_mul (-4 / (π * √π))
  have hc := (Complex.continuous_ofReal.tendsto _).comp h
  simp only [mul_zero, Complex.ofReal_zero] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (shear_traction_gaussian_mixture hp hpInt hz hBound v x).symm

end Coelestis.Elasticity
