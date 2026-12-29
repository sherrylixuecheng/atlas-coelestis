import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# EA-22 · Planar inverse-distance kernel in the Boussinesq transform convention

Represent the Euclidean surface by the complex plane. Integrate real Gaussian profiles over
a finite positive range of widths, using complex values for the Fourier transform. The regularized
kernel is integrable, and Fubini gives its Fourier transform by integrating the individual
Gaussian transforms. The untruncated Gaussian profile integrals agree off the spatial and
frequency origins, respectively, with the inverse radial distances `1/‖x‖` and `1/‖ξ‖`.

Mathlib's transform convention uses `e^(-2π i ⟪x,ξ⟫)`. Angular wavenumber is therefore
`k = 2π ‖ξ‖`. The Boussinesq spatial coefficient `(1-ν²)/(π E)` times the spectral
`1/‖ξ‖` then agrees with the compliance `2(1-ν²)/(E k)` of the depth-mode problem.
Dominated convergence against bounded integrable tests with integrable Fourier transforms
gives the weak Fourier identity for the uncut kernel. Pressure convolution and full
half-space superposition with its boundary trace are separate analytical steps.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- Finite positive Gaussian band for the inverse-distance kernel, before multiplying
by the common factor `2/√π`. -/
noncomputable def boussinesqGaussianBand (a b : ℝ) (x : ℂ) : ℂ :=
  ∫ t in Icc a b, Complex.ofReal (exp (-(t ^ 2) * ‖x‖ ^ 2))

private lemma boussinesq_gaussian_fourier_at {t : ℝ} (ht : 0 < t) (ξ : ℂ) :
    𝓕 (fun x : ℂ => Complex.ofReal (exp (-(t ^ 2) * ‖x‖ ^ 2))) ξ =
      Complex.ofReal (π / t ^ 2 * exp (-(π ^ 2) * ‖ξ‖ ^ 2 / t ^ 2)) := by
  have hb : 0 < (↑(t ^ 2) : ℂ).re := by simpa only [Complex.ofReal_re] using sq_pos_of_pos ht
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.finrank_real_complex, Nat.cast_ofNat,
    div_self (show (2 : ℂ) ≠ 0 by norm_num), Complex.cpow_one] using
    (fourier_gaussian_innerProductSpace hb ξ)

private lemma boussinesq_gaussian_dom {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℂ => exp (-(a ^ 2) * ‖x‖ ^ 2)) := by
  have hb : 0 < (↑(a ^ 2) : ℂ).re := by simpa only [Complex.ofReal_re] using sq_pos_of_pos ha
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : ℂ)).norm
  convert h using 2 with x
  rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- Fourier transform of the Gaussian band in two horizontal dimensions. -/
theorem boussinesq_gaussian_band_fourier {a b : ℝ} (ha : 0 < a) (ξ : ℂ) :
    Integrable (boussinesqGaussianBand a b) ∧
      𝓕 (boussinesqGaussianBand a b) ξ =
        ∫ t in Icc a b, Complex.ofReal
          (π / t ^ 2 * exp (-(π ^ 2) * ‖ξ‖ ^ 2 / t ^ 2)) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = (volume : Measure ℝ) (Icc a b) from Measure.restrict_apply_univ _]
    exact isCompact_Icc.measure_lt_top⟩
  let G (z : ℝ × ℂ) := Complex.ofReal (exp (-(z.1 ^ 2) * ‖z.2‖ ^ 2))
  let c (x : ℂ) := Complex.exp ((↑(-2 * π * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I)
  have hC (x : ℂ) : ‖c x‖ = 1 := by simp [c, Complex.norm_exp, Complex.mul_re]
  have hDom := (boussinesq_gaussian_dom ha).comp_snd μ
  have hBound : ∀ᵐ z ∂μ.prod (volume : Measure ℂ),
      ‖G z‖ ≤ exp (-(a ^ 2) * ‖z.2‖ ^ 2) := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le
      (by unfold G; fun_prop) (by fun_prop))]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    exact ae_of_all _ fun x => by
      unfold G
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg ((sq_le_sq₀ ha.le (ha.le.trans ht.1)).mpr ht.1)) (sq_nonneg _)
  have hG : Integrable G (μ.prod volume) := hDom.mono' (by unfold G; fun_prop) hBound
  have hWeighted : Integrable (fun z : ℝ × ℂ => c z.2 * G z) (μ.prod volume) := by
    refine hDom.mono' (by unfold c G; fun_prop) ?_
    filter_upwards [hBound] with z hz
    simpa only [norm_mul, hC, one_mul] using hz
  refine ⟨hG.integral_prod_right, ?_⟩
  rw [Real.fourier_eq']
  change (∫ x : ℂ, c x * ∫ t, G (t, x) ∂μ) = _
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (f := fun t x => c x * G (t, x)) hWeighted]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
  change (∫ x : ℂ, c x * G (t, x)) = _
  rw [← show 𝓕 (fun x : ℂ => G (t, x)) ξ = ∫ x : ℂ, c x * G (t, x) from
    by rw [Real.fourier_eq']; rfl]
  exact boussinesq_gaussian_fourier_at (ha.trans_le ht.1) ξ

/-- Uncut spatial Gaussian profile, away from the spatial origin. -/
theorem boussinesq_uncut_spatial_profile {r : ℝ} (hr : 0 < r) :
    2 / √π * ∫ t : ℝ in Ioi 0, exp (-(t ^ 2) * r ^ 2) = r⁻¹ := by
  simp_rw [show ∀ t : ℝ, -(t ^ 2) * r ^ 2 = -(r ^ 2) * t ^ 2 by intro t; ring]
  rw [integral_gaussian_Ioi, sqrt_div pi_pos.le, sqrt_sq hr.le]
  field_simp [hr.ne', (sqrt_pos.mpr pi_pos).ne']

/-- Uncut spectral Gaussian profile, away from the frequency origin. -/
theorem boussinesq_uncut_frequency_profile {r : ℝ} (hr : 0 < r) :
    2 / √π * ∫ t : ℝ in Ioi 0, π / t ^ 2 * exp (-(π ^ 2) * r ^ 2 / t ^ 2) = r⁻¹ := by
  let A := π * r
  have hA : 0 < A := mul_pos pi_pos hr
  have hImage : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (show 0 < t⁻¹ from inv_pos.mpr (show 0 < t from ht))
    · intro hy
      exact ⟨y⁻¹, (show 0 < y⁻¹ from inv_pos.mpr (show 0 < y from hy)), inv_inv y⟩
  have hSub := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun t : ℝ => t⁻¹)
    (f' := fun t : ℝ => -(t ^ 2)⁻¹) measurableSet_Ioi
    (fun t ht => hasDerivWithinAt_inv ((show 0 < t from ht).ne') (Ioi 0))
    (fun x _ y _ h => inv_injective h)
    (fun u => exp (-(A ^ 2) * u ^ 2))
  rw [hImage] at hSub
  have hScale :
      (∫ t : ℝ in Ioi 0, π / t ^ 2 * exp (-(π ^ 2) * r ^ 2 / t ^ 2)) =
        π * ∫ u : ℝ in Ioi 0, exp (-(A ^ 2) * u ^ 2) := by
    rw [hSub, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹), smul_eq_mul]
    have hExp : -(π ^ 2) * r ^ 2 / t ^ 2 = -(A ^ 2) * (t⁻¹) ^ 2 := by
      unfold A
      field_simp [ht0.ne'] <;> ring
    rw [hExp, div_eq_mul_inv, mul_assoc]
  rw [hScale, integral_gaussian_Ioi, sqrt_div pi_pos.le, sqrt_sq hA.le]
  unfold A
  field_simp [hr.ne', pi_ne_zero, (sqrt_pos.mpr pi_pos).ne'] <;> ring


private noncomputable def boussinesqBandRadius (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma bandRadius_pos (n : ℕ) : 0 < boussinesqBandRadius n := by
  unfold boussinesqBandRadius
  positivity

/-- The inverse-radius singularity is integrable on the planar unit disk. -/
theorem boussinesq_inverse_radius_unit_integrable :
    Integrable ((Metric.ball (0 : ℂ) 1).indicator (fun x : ℂ => ‖x‖⁻¹)) := by
  let K : ℂ → ℝ := fun x => ‖x‖⁻¹
  have hK : Measurable K := by unfold K; fun_prop
  change Integrable ((Metric.ball (0 : ℂ) 1).indicator K)
  apply (integrable_indicator_iff measurableSet_ball).2
  have hDim : 1 ≤ Module.finrank ℝ ℂ := by norm_num [Complex.finrank_real_complex]
  refine integrableOn_ball_of_norm_le_rpow hDim (α := 1) (C := 1)
    (by norm_num [Complex.finrank_real_complex]) ?_ hK.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    simp [K, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      Real.rpow_neg (norm_nonneg x)]

/-- Local integrability of inverse radius, combined with a bounded integrable multiplier. -/
theorem boussinesq_weighted_inverse_radius_integrable {φ : ℂ → ℂ}
    (hMeas : Measurable φ) (hInt : Integrable φ) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ x, ‖φ x‖ ≤ M) :
    Integrable (fun x : ℂ => ‖φ x‖ * ‖x‖⁻¹) := by
  let K : ℂ → ℝ := fun x => ‖x‖⁻¹
  let K₁ := (Metric.ball (0 : ℂ) 1).indicator K
  have hK₁ : Integrable K₁ := boussinesq_inverse_radius_unit_integrable
  apply ((hK₁.const_mul M).add hInt.norm).mono'
  · fun_prop
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))]
    change ‖φ x‖ * ‖x‖⁻¹ ≤ M * K₁ x + ‖φ x‖
    by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
    · rw [show K₁ x = ‖x‖⁻¹ from indicator_of_mem hx _]
      exact (mul_le_mul_of_nonneg_right (hBound x) (inv_nonneg.mpr (norm_nonneg _))).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · rw [show K₁ x = 0 from indicator_of_notMem hx _, mul_zero, zero_add]
      have hRadius : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hRadius)

private lemma gaussian_band_pairing_limit {φ : ℂ → ℂ} (hMeas : Measurable φ)
    (hMajor : Integrable (fun x : ℂ => ‖φ x‖ * ‖x‖⁻¹))
    {F : ℂ → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hNonneg : ∀ x t, 0 < t → 0 ≤ F x t)
    (hProfile : ∀ x : ℂ, x ≠ 0 → 2 / √π * (∫ t in Ioi (0 : ℝ), F x t) = ‖x‖⁻¹) :
    Tendsto (fun n : ℕ => ∫ x : ℂ, φ x * Complex.ofReal
      (2 / √π * ∫ t in Icc (boussinesqBandRadius n)⁻¹ (boussinesqBandRadius n), F x t))
      atTop (𝓝 (∫ x : ℂ, φ x * Complex.ofReal (‖x‖⁻¹))) := by
  let B (n : ℕ) := Icc (boussinesqBandRadius n)⁻¹ (boussinesqBandRadius n)
  have hWNonneg : 0 ≤ 2 / √π := by positivity
  have hSub (n : ℕ) : B n ⊆ Ioi (0 : ℝ) := fun _ ht =>
    (inv_pos.mpr (bandRadius_pos n)).trans_le ht.1
  have hUnion : (⋃ n, B n) = Ioi (0 : ℝ) := by
    apply subset_antisymm (iUnion_subset hSub)
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge (max t t⁻¹)
    have hAbove : max t t⁻¹ ≤ boussinesqBandRadius n := by unfold boussinesqBandRadius; linarith
    exact mem_iUnion.mpr ⟨n, (inv_le_comm₀ (bandRadius_pos n) ht).2
      ((le_max_right _ _).trans hAbove), (le_max_left _ _).trans hAbove⟩
  have hMono : Monotone B := by
    intro m n hmn
    have hRadius : boussinesqBandRadius m ≤ boussinesqBandRadius n := by
      unfold boussinesqBandRadius
      exact add_le_add_left (by exact_mod_cast hmn) _
    exact Icc_subset_Icc (inv_anti₀ (bandRadius_pos m) hRadius) hRadius
  have hProfileInt (x : ℂ) (hx : x ≠ 0) : IntegrableOn (F x) (Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero
    intro hZero
    have h := hProfile x hx
    rw [hZero, mul_zero] at h
    exact (inv_pos.mpr (norm_pos_iff.mpr hx)).ne' h.symm
  have hAway : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hMeasBand (n : ℕ) : AEStronglyMeasurable (fun x : ℂ =>
      φ x * Complex.ofReal (2 / √π * ∫ t in B n, F x t)) volume := by
    have hInner : Measurable (fun x : ℂ => ∫ t in B n, F x t) :=
      hF.stronglyMeasurable.integral_prod_right.measurable
    exact (hMeas.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul hInner))).aestronglyMeasurable
  apply tendsto_integral_of_dominated_convergence (fun x : ℂ => ‖φ x‖ * ‖x‖⁻¹) hMeasBand hMajor
  · intro n
    filter_upwards [hAway] with x hx
    rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hWNonneg
      (setIntegral_nonneg measurableSet_Icc fun t ht => hNonneg x t (hSub n ht)))]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← hProfile x hx]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hProfileInt x hx)
        ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => hNonneg x t ht)
        (hSub n).eventuallySubset) hWNonneg
  · filter_upwards [hAway] with x hx
    have hIntUnion : IntegrableOn (F x) (⋃ n, B n) := by rw [hUnion]; exact hProfileInt x hx
    have hLimit := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hMono hIntUnion
    rw [hUnion] at hLimit
    have hScale := hLimit.const_mul (2 / √π)
    rw [hProfile x hx] at hScale
    exact ((Complex.continuous_ofReal.tendsto _).comp hScale).const_mul _

/-- Weak kernel pairing with an inverse-radius weighted spectral moment. -/
theorem boussinesq_planar_kernel_weak_fourier_of_weighted {φ : ℂ → ℂ} (hMeas : Measurable φ)
    (hInt : Integrable φ) (hWeighted : Integrable (fun ξ : ℂ => ‖𝓕 φ ξ‖ * ‖ξ‖⁻¹)) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ x, ‖φ x‖ ≤ M) :
    (∫ x : ℂ, φ x * Complex.ofReal (‖x‖⁻¹)) =
      ∫ ξ : ℂ, 𝓕 φ ξ * Complex.ofReal (‖ξ‖⁻¹) := by
  let c : ℂ := Complex.ofReal (2 / √π)
  let band (n : ℕ) := boussinesqGaussianBand (boussinesqBandRadius n)⁻¹ (boussinesqBandRadius n)
  have hHat : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hInt
  have hPhysical :
      Tendsto (fun n : ℕ => ∫ x : ℂ, 𝓕 φ x * (c * band n x))
        atTop (𝓝 (∫ x : ℂ, 𝓕 φ x * Complex.ofReal (‖x‖⁻¹))) := by
    have h := gaussian_band_pairing_limit hHat.measurable hWeighted
      (F := fun x t => exp (-(t ^ 2) * ‖x‖ ^ 2)) (by unfold Function.uncurry; fun_prop)
      (fun _ _ _ => (exp_pos _).le)
      (fun x hx => boussinesq_uncut_spatial_profile (norm_pos_iff.mpr hx))
    simpa only [c, band, boussinesqGaussianBand, Complex.ofReal_mul, ← integral_complex_ofReal]
      using h
  have hBandFourier (n : ℕ) (x : ℂ) :
      𝓕 (band n) x = ∫ t in Icc (boussinesqBandRadius n)⁻¹ (boussinesqBandRadius n),
        Complex.ofReal (π / t ^ 2 * exp (-(π ^ 2) * ‖x‖ ^ 2 / t ^ 2)) :=
    (boussinesq_gaussian_band_fourier (b := boussinesqBandRadius n)
      (inv_pos.mpr (bandRadius_pos n)) x).2
  have hSpectral :
      Tendsto (fun n : ℕ => ∫ x : ℂ, φ x * (c * 𝓕 (band n) x))
        atTop (𝓝 (∫ x : ℂ, φ x * Complex.ofReal (‖x‖⁻¹))) := by
    simp_rw [hBandFourier]
    have h := gaussian_band_pairing_limit hMeas (boussinesq_weighted_inverse_radius_integrable hMeas hInt hM hBound)
      (F := fun x t => π / t ^ 2 * exp (-(π ^ 2) * ‖x‖ ^ 2 / t ^ 2))
      (by unfold Function.uncurry; fun_prop) (fun _ _ _ => by positivity)
      (fun x hx => boussinesq_uncut_frequency_profile (norm_pos_iff.mpr hx))
    simpa only [c, Complex.ofReal_mul, ← integral_complex_ofReal] using h
  have hPair (n : ℕ) :
      (∫ x : ℂ, φ x * (c * 𝓕 (band n) x)) = ∫ x : ℂ, 𝓕 φ x * (c * band n x) := by
    have hBandInt : Integrable (band n) :=
      (boussinesq_gaussian_band_fourier (b := boussinesqBandRadius n)
        (inv_pos.mpr (bandRadius_pos n)) (0 : ℂ)).1
    have hSwap :
        (∫ x : ℂ, φ x * 𝓕 (band n) x) = ∫ x : ℂ, 𝓕 φ x * band n x := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℂ)
        Real.continuous_fourierChar continuous_inner hBandInt hInt
      change (∫ x : ℂ, φ x * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) (band n) x) =
        ∫ x : ℂ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) φ x * band n x
      simpa only [smul_eq_mul, flip_innerₗ, mul_comm] using h
    simp_rw [mul_left_comm _ c, integral_const_mul]
    rw [hSwap]
  exact tendsto_nhds_unique_of_forall hSpectral hPhysical hPair

/-- Weak Fourier identity for the nonintegrable planar inverse-distance kernel.
The test and its Fourier transform are integrable, and the test is bounded.
No Fourier integral of the unregularized kernel is taken. -/
theorem boussinesq_planar_kernel_weak_fourier {φ : ℂ → ℂ} (hMeas : Measurable φ)
    (hInt : Integrable φ) (hFourierInt : Integrable (𝓕 φ)) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ x, ‖φ x‖ ≤ M) :
    (∫ x : ℂ, φ x * Complex.ofReal (‖x‖⁻¹)) =
      ∫ ξ : ℂ, 𝓕 φ ξ * Complex.ofReal (‖ξ‖⁻¹) := by
  have hHat : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hInt
  have hWeighted := boussinesq_weighted_inverse_radius_integrable hHat.measurable hFourierInt
    (integral_nonneg fun _ => norm_nonneg _) (Real.norm_fourier_le_integral_norm φ)
  exact boussinesq_planar_kernel_weak_fourier_of_weighted hMeas hInt hWeighted hM hBound

end Coelestis.Elasticity
