import Coelestis.NuclearPhysics.Yukawa
import Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficient
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# NP-05 · Three-dimensional Fourier transform and weak source of the massive Yukawa kernel

For positive mass parameter `m` in units `ħ = c = 1`, the existing static scalar kernel
`g exp(−m ‖x‖)/(4π ‖x‖)` is integrable on all of Euclidean three-space. Its point value at the
origin is irrelevant to integration. The angular integral uses actual surface measure and
its uniform coordinate projection; the radial integral converges at zero and infinity.
With Mathlib's Fourier phase `exp(−2π i ⟨x,ξ⟩)`, the exact transform is
`g/(m² + 4π² ‖ξ‖²)`, including at zero frequency.

Pairing the same kernel with `(-Δ+m²) φ` on Schwartz tests gives `g φ(0)`. This identifies the
normalized point source throughout three-space. The result is a fixed-mass static scalar
Green function. It does not derive a relativistic scattering amplitude or internal spin terms.

Catalogue id: NP-05. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex MeasureTheory Set
open scoped FourierTransform Laplacian RealInnerProductSpace InnerProductSpace SchwartzMap Pointwise ComplexConjugate

/-- The massive Yukawa kernel in three dimensions, including its chosen value at the origin. -/
noncomputable def yukawaKernelThree (g m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (yukawa g m ‖x‖ : ℂ)

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private noncomputable def yukawaRadialWeight (g m r : ℝ) : ℝ :=
  g / (4 * Real.pi) * (r * Real.exp (-(m * r)))

private theorem yukawa_radial_weight_eq (g m : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * yukawa g m r = yukawaRadialWeight g m r := by
  unfold yukawaRadialWeight yukawa
  field_simp [Real.pi_ne_zero, hr.ne'] <;> ring

private theorem yukawa_radial_weight_integrable (g : ℝ) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (yukawaRadialWeight g m) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) (by norm_num) hm
  change Integrable (fun r : ℝ => g / (4 * Real.pi) * (r * Real.exp (-(m * r))))
    (volume.restrict (Ioi 0))
  simpa only [Real.rpow_one, neg_mul] using h.const_mul (g / (4 * Real.pi))

private theorem yukawa_real_kernel_integrable (g : ℝ) {m : ℝ} (hm : 0 < m) :
    Integrable (fun x : E₃ => yukawa g m ‖x‖) := by
  have hMeas : Measurable (fun x : E₃ => yukawa g m ‖x‖) := by unfold yukawa; fun_prop
  have hRad : IntegrableOn (yukawaRadialWeight g m) (Ioi 0) := yukawa_radial_weight_integrable g hm
  refine ⟨hMeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [lintegral_eq_sphereMeasure_radial _ hMeas.norm.ennreal_ofReal]
  have hω : (fun ω : E₃ => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal ‖yukawa g m ‖r • ω‖‖) =ᵐ[sphereMeasure]
        (fun _ : E₃ => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖yukawaRadialWeight g m r‖) := by
    filter_upwards [ae_sphereMeasure_norm] with ω hω
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := mem_Ioi.mp hr
    change ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ‖yukawa g m ‖r • ω‖‖ =
      ENNReal.ofReal ‖yukawaRadialWeight g m r‖
    rw [norm_smul, Real.norm_of_nonneg hr'.le, hω, mul_one, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    rw [← yukawa_radial_weight_eq g m hr', norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
  rw [lintegral_congr_ae hω, lintegral_const, sphereMeasure_univ]
  exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_norm _).1 hRad.hasFiniteIntegral)
    ENNReal.ofReal_lt_top

/-- The point singularity is locally integrable and the positive mass gives integrable decay
at infinity. -/
theorem yukawa_kernel_three_integrable (g : ℝ) {m : ℝ} (hm : 0 < m) :
    Integrable (yukawaKernelThree g m) := (yukawa_real_kernel_integrable g hm).ofReal

private theorem yukawa_cosine_interval (a : ℝ) :
    (∫ u in (-1 : ℝ)..1, Real.cos (a * u)) = 2 * Real.sinc a := by
  by_cases ha : a = 0
  · norm_num [ha]
  · have h := intervalIntegral.mul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (f := Real.cos) a
    rw [integral_cos] at h
    rw [Real.sinc_of_ne_zero ha, ← mul_div_assoc]
    rw [mul_neg, mul_one, Real.sin_neg] at h
    apply (eq_div_iff ha).2
    linarith

private theorem yukawa_cosine_sphere (v : E₃) (a : ℝ) :
    (∫ ω, Real.cos (a * ⟪ω, v⟫_ℝ) ∂sphereMeasure) =
      4 * Real.pi * Real.sinc (a * ‖v‖) := by
  by_cases hv : v = 0
  · subst v
    simp [integral_const, Measure.real, sphereMeasure_univ, Real.pi_pos.le]
  let u := ‖v‖⁻¹ • v
  let e : E₃ := EuclideanSpace.single 0 1
  let R := (ℝ ∙ (u - e))ᗮ.reflection
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hvn]
  have hR : R u = e := Submodule.reflection_sub (by rw [hu]; simp [e, PiLp.norm_single])
  have hRv : R v = ‖v‖ • e := by
    have heq : v = ‖v‖ • u := by simp [u, smul_smul, hvn]
    conv_lhs => rw [heq]
    rw [map_smul, hR]
  have hCoord : (∫ ω, Real.cos (a * ⟪ω, v⟫_ℝ) ∂sphereMeasure) =
      ∫ ω, Real.cos ((a * ‖v‖) * ω 0) ∂sphereMeasure := by
    rw [← integral_sphereMeasure_comp_isometry R (fun ω => Real.cos ((a * ‖v‖) * ω 0))]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    apply congrArg Real.cos
    have h := R.inner_map_map ω v
    rw [hRv, real_inner_smul_right] at h
    dsimp [e] at h
    rw [EuclideanSpace.inner_single_right] at h
    rw [← h]
    simp only [one_mul, RCLike.conj_to_real]
    ring
  rw [hCoord, ← integral_map (φ := fun x : E₃ => x 0) (by fun_prop)
    (by fun_prop : Continuous (fun t : ℝ => Real.cos ((a * ‖v‖) * t))).aestronglyMeasurable,
    sphereMeasure_map_coord, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    yukawa_cosine_interval]
  ring

private theorem yukawa_laplace_sine (a : ℝ) {m : ℝ} (hm : 0 < m) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-(m * r)) * Real.sin (a * r)) = a / (m ^ 2 + a ^ 2) := by
  let z : ℂ := -(m : ℂ) + (a : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z] using neg_neg_of_pos hm
  have hInt := integrableOn_exp_mul_complex_Ioi hz 0
  have h := congrArg Complex.im (integral_exp_mul_complex_Ioi hz 0)
  change Complex.imCLM (∫ r in Ioi (0 : ℝ), Complex.exp (z * (r : ℂ))) = _ at h
  rw [← Complex.imCLM.integral_comp_comm hInt] at h
  change (∫ r in Ioi (0 : ℝ), (Complex.exp (z * (r : ℂ))).im) = _ at h
  have hIm (r : ℝ) : (Complex.exp (z * (r : ℂ))).im =
      Real.exp (-(m * r)) * Real.sin (a * r) := by
    simp [Complex.exp_im, Complex.mul_re, Complex.mul_im, z, neg_mul]
  simp_rw [hIm] at h
  rw [h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  simp only [Complex.div_im, Complex.normSq_apply, z,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, zero_mul, mul_zero, mul_one, add_zero, zero_add,
    sub_zero, neg_zero]
  ring_nf

private theorem yukawa_radial_sinc_integral (g a : ℝ) {m : ℝ} (hm : 0 < m) :
    (∫ r in Ioi (0 : ℝ), yukawaRadialWeight g m r * Real.sinc (a * r)) =
      (g / (4 * Real.pi)) / (m ^ 2 + a ^ 2) := by
  by_cases ha : a = 0
  · subst a
    have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hm
    have hΓ2 : Real.Gamma 2 = 1 := by
      convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
    have hMoment : (∫ r in Ioi (0 : ℝ), r * Real.exp (-(m * r))) = (1 / m) ^ 2 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at hΓ
      simpa [Real.rpow_natCast, Real.rpow_one, hΓ2] using hΓ
    simp only [zero_mul, Real.sinc_zero, mul_one, zero_pow (by decide : 2 ≠ 0), add_zero, yukawaRadialWeight]
    rw [integral_const_mul, hMoment]
    field_simp
  · have hIntegrand : ∀ r ∈ Ioi (0 : ℝ), yukawaRadialWeight g m r * Real.sinc (a * r) =
        (g / (4 * Real.pi) / a) * (Real.exp (-(m * r)) * Real.sin (a * r)) := by
      intro r hr
      rw [Real.sinc_of_ne_zero (mul_ne_zero ha (mem_Ioi.mp hr).ne'), yukawaRadialWeight]
      field_simp [ha, (mem_Ioi.mp hr).ne', Real.pi_ne_zero] <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioi hIntegrand, integral_const_mul, yukawa_laplace_sine a hm]
    field_simp

private theorem yukawa_kernel_three_cosine (g : ℝ) {m : ℝ} (hm : 0 < m) (ξ : E₃) :
    (∫ x : E₃, yukawa g m ‖x‖ * Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) =
      g / (m ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := by
  let b : ℝ := 2 * Real.pi
  let W := yukawaRadialWeight g m
  let F : E₃ → ℝ := fun x => yukawa g m ‖x‖ * Real.cos (b * ⟪x, ξ⟫_ℝ)
  let G (ω : E₃) (r : ℝ) := W r * Real.cos ((b * r) * ⟪ω, ξ⟫_ℝ)
  have hF : Integrable F := by
    have h := yukawa_real_kernel_integrable g hm
    refine h.norm.mono' (h.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, show F x = yukawa g m ‖x‖ * Real.cos (b * ⟪x, ξ⟫_ℝ) from rfl, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hProd : Integrable (Function.uncurry G) (sphereMeasure.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hW : Integrable W (volume.restrict (Ioi (0 : ℝ))) := yukawa_radial_weight_integrable g hm
    have hmG : Continuous (Function.uncurry G) := by unfold Function.uncurry G W yukawaRadialWeight; fun_prop
    refine (hW.norm.comp_snd sphereMeasure).mono' hmG.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖W p.2 * Real.cos ((b * p.2) * ⟪p.1, ξ⟫_ℝ)‖ ≤ ‖W p.2‖
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  change (∫ x, F x) = _
  rw [integral_eq_sphereMeasure_radial F hF]
  calc
    _ = ∫ ω, (∫ r in Ioi (0 : ℝ), G ω r) ∂sphereMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_sphereMeasure_norm] with ω hω
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 < r := mem_Ioi.mp hr
      have hnorm : ‖r • ω‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr'.le]
      simp only [F, hnorm, G, real_inner_smul_left, smul_eq_mul, ← mul_assoc]
      rw [yukawa_radial_weight_eq g m hr']
    _ = ∫ r in Ioi (0 : ℝ), ∫ ω, G ω r ∂sphereMeasure := integral_integral_swap hProd
    _ = ∫ r in Ioi (0 : ℝ), (4 * Real.pi) * (W r * Real.sinc ((b * ‖ξ‖) * r)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      change (∫ ω, W r * Real.cos ((b * r) * ⟪ω, ξ⟫_ℝ) ∂sphereMeasure) =
        (4 * Real.pi) * (W r * Real.sinc ((b * ‖ξ‖) * r))
      rw [integral_const_mul, yukawa_cosine_sphere ξ (b * r)]
      rw [show b * r * ‖ξ‖ = b * ‖ξ‖ * r by ring]
      ring
    _ = _ := by
      rw [integral_const_mul, yukawa_radial_sinc_integral g (b * ‖ξ‖) hm]
      rw [mul_pow]
      dsimp only [b]
      field_simp [Real.pi_ne_zero]

/-- In Mathlib's Fourier convention the three-dimensional Yukawa transform equals the exact
static massive propagator at every frequency, including zero. -/
theorem yukawa_kernel_three_fourier (g : ℝ) {m : ℝ} (hm : 0 < m)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (yukawaKernelThree g m) ξ = ((g / (m ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let θ (x : E₃) := -2 * Real.pi * ⟪x, ξ⟫_ℝ
  let F (x : E₃) : ℂ := Complex.exp ((θ x : ℂ) * Complex.I) * yukawaKernelThree g m x
  have hPhase : Continuous (fun x : E₃ => Complex.exp ((θ x : ℂ) * Complex.I)) := by dsimp [θ]; fun_prop
  have hK := yukawa_kernel_three_integrable g hm
  have hF : Integrable F := by
    refine hK.norm.mono' (hPhase.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
    filter_upwards with x
    simp [F, Complex.norm_exp]
  rw [Real.fourier_eq']
  change (∫ x, F x) = _
  apply Complex.ext
  · change Complex.reCLM (∫ x, F x) = _
    rw [← Complex.reCLM.integral_comp_comm hF, Complex.ofReal_re, ← yukawa_kernel_three_cosine g hm ξ]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change (F x).re = _
    simp only [F, yukawaKernelThree, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, θ]
    rw [show -2 * Real.pi * ⟪x, ξ⟫_ℝ = -(2 * Real.pi * ⟪x, ξ⟫_ℝ) by ring, Real.cos_neg]
    ring
  · rw [Complex.ofReal_im]
    apply Complex.conj_eq_iff_im.mp
    rw [← integral_conj, ← integral_neg_eq_self F volume]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hθ : conj ((θ x : ℂ) * Complex.I) = (θ (-x) : ℂ) * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, θ, inner_neg_left]
      push_cast
      ring
    simp [F, yukawaKernelThree, ← Complex.exp_conj, hθ, norm_neg]

private theorem yukawa_schwartz_source_fourier (m : ℝ) (φ : 𝓢(E₃, ℂ)) :
    let S := -Δ φ + (m ^ 2 : ℝ) • φ
    ∀ ξ : E₃, (𝓕 S) ξ = ((m ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 φ) ξ := by
  intro S ξ
  let T := SchwartzMap.smulLeftCLM ℂ (fun ξ : E₃ => ‖ξ‖ ^ 2) (𝓕 φ)
  have hT : ∀ ξ : E₃, T ξ = ‖ξ‖ ^ 2 • (𝓕 φ) ξ :=
    fun ξ => SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) _ ξ
  have hL : Δ φ = -((2 * Real.pi) ^ 2 : ℝ) • 𝓕⁻ T := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply]
  have hTrans : 𝓕 S = ((2 * Real.pi) ^ 2 : ℝ) • T + (m ^ 2 : ℝ) • (𝓕 φ) := by
    dsimp only [S]
    rw [hL, neg_smul, neg_neg, FourierTransform.fourier_add, FourierTransform.fourier_smul,
      FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  rw [hTrans]
  simp [hT, SchwartzMap.add_apply, SchwartzMap.smul_apply, Complex.real_smul, ofReal_add,
    ofReal_mul, ofReal_pow]
  ring

private theorem yukawa_fourier_inverse_pair (K : E₃ → ℂ) (hK : Integrable K) (S : 𝓢(E₃, ℂ)) :
    (∫ x : E₃, K x * S x) = ∫ ξ : E₃, (𝓕 K) ξ * (𝓕⁻ S : 𝓢(E₃, ℂ)) ξ := by
  let T : 𝓢(E₃, ℂ) := 𝓕⁻ S
  have hL : Continuous (fun p : E₃ × E₃ => (innerₗ E₃) p.1 p.2) :=
    by simpa only [innerₗ_apply_apply] using continuous_inner
  have hFlip := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure E₃)) (ν := (volume : Measure E₃)) (L := innerₗ E₃)
    (f := K) (g := (T : E₃ → ℂ)) Real.continuous_fourierChar hL hK T.integrable
  rw [flip_innerₗ E₃] at hFlip
  have hFlip' : (∫ ξ, (𝓕 K) ξ * T ξ) = ∫ x, K x * (𝓕 (T : E₃ → ℂ)) x := by
    exact hFlip
  rw [← SchwartzMap.fourier_coe] at hFlip'
  have hT : 𝓕 T = S := FourierTransform.fourier_fourierInv_eq S
  rw [hT] at hFlip'
  exact hFlip'.symm

private theorem yukawa_schwartz_source_fourierInv (m : ℝ) (φ : 𝓢(E₃, ℂ)) :
    let S := -Δ φ + (m ^ 2 : ℝ) • φ
    ∀ ξ : E₃, (𝓕⁻ S) ξ = ((m ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕⁻ φ) ξ := by
  intro S ξ
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  simpa [S, norm_neg] using yukawa_schwartz_source_fourier m φ (-ξ)

private theorem yukawa_integral_fourierInv (φ : 𝓢(E₃, ℂ)) :
    (∫ ξ : E₃, (𝓕⁻ φ) ξ) = φ 0 := by
  let T : 𝓢(E₃, ℂ) := 𝓕⁻ φ
  have hInverse : (𝓕 T : 𝓢(E₃, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
  have hZero : (𝓕 (T : E₃ → ℂ)) 0 = φ 0 := by
    rw [← SchwartzMap.fourier_coe, hInverse]
  change (∫ ξ : E₃, T ξ) = φ 0
  rw [← hZero, Real.fourier_eq]
  simp

private theorem yukawa_weak_pairing (K : E₃ → ℂ) (hK : Integrable K)
    (S φ : 𝓢(E₃, ℂ)) (g : ℂ) (d : E₃ → ℂ)
    (hNonzero : ∀ ξ, d ξ ≠ 0)
    (hKernel : ∀ ξ, (𝓕 K) ξ = g / d ξ)
    (hSource : ∀ ξ, (𝓕⁻ S) ξ = d ξ * (𝓕⁻ φ) ξ) :
    (∫ x, K x * S x) = g * φ 0 := by
  let P : E₃ → ℂ := 𝓕 K
  let T : 𝓢(E₃, ℂ) := 𝓕⁻ S
  let W : 𝓢(E₃, ℂ) := 𝓕⁻ φ
  have hPair : (∫ x : E₃, K x * S x) = ∫ ξ : E₃, P ξ * T ξ :=
    yukawa_fourier_inverse_pair K hK S
  have hCancel : (∫ ξ : E₃, P ξ * T ξ) = ∫ ξ : E₃, g * W ξ := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ξ => ?_
    have hP : P ξ = g / d ξ := hKernel ξ
    have hT : T ξ = d ξ * W ξ := hSource ξ
    change P ξ * T ξ = g * W ξ
    rw [hP, hT, ← mul_assoc, div_mul_cancel₀ _ (hNonzero ξ)]
  have hIntegral : (∫ ξ : E₃, W ξ) = φ 0 := yukawa_integral_fourierInv φ
  exact hPair.trans (hCancel.trans (by rw [integral_const_mul, hIntegral]))

/-- The actual three-dimensional point-source equation in the weak Schwartz-test form. -/
theorem yukawa_kernel_three_weak_source (g : ℝ) {m : ℝ} (hm : 0 < m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (∫ x, yukawaKernelThree g m x * (-(Δ φ) x + (m ^ 2 : ℝ) • φ x)) = (g : ℂ) * φ 0 := by
  let S : 𝓢(E₃, ℂ) := -Δ φ + (m ^ 2 : ℝ) • φ
  let K : E₃ → ℂ := yukawaKernelThree g m
  let d (ξ : E₃) : ℝ := m ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2
  have hNonzero (ξ : E₃) : (d ξ : ℂ) ≠ 0 := by
    have hd : 0 < d ξ := by dsimp [d]; positivity
    exact_mod_cast hd.ne'
  have hKernel (ξ : E₃) : (𝓕 K) ξ = (g : ℂ) / (d ξ : ℂ) := by
    have h : (𝓕 K) ξ = ((g / d ξ : ℝ) : ℂ) := yukawa_kernel_three_fourier g hm ξ
    rw [h, Complex.ofReal_div]
  have hSource (ξ : E₃) : (𝓕⁻ S) ξ = (d ξ : ℂ) * (𝓕⁻ φ) ξ :=
    yukawa_schwartz_source_fourierInv m φ ξ
  have hPair : (∫ x, K x * S x) = (g : ℂ) * φ 0 :=
    yukawa_weak_pairing K (yukawa_kernel_three_integrable g hm) S φ g (fun ξ => (d ξ : ℂ))
      hNonzero hKernel hSource
  simpa only [K, S, add_apply, neg_apply, smul_apply] using hPair

end Coelestis.NuclearPhysics
