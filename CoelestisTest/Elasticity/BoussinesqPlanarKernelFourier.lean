import Coelestis.Elasticity.BoussinesqPlanarKernelFourier

/-!
# EA-22 · Fourier normalization for the planar Boussinesq kernel

A unit-to-two Gaussian band is integrable. Away from the origins the normalized
spatial and frequency integrals both give the reciprocal radius.
-/

set_option autoImplicit false

open Real Set MeasureTheory Coelestis.Elasticity

example : Integrable (boussinesqGaussianBand 1 2) :=
  (boussinesq_gaussian_band_fourier (a := 1) (b := 2) (by norm_num) 0).1

example : 2 / √π * ∫ t : ℝ in Ioi 0, exp (-(t ^ 2) * 1 ^ 2) = 1 := by
  simpa using boussinesq_uncut_spatial_profile (r := 1) (by norm_num)

example : 2 / √π * ∫ t : ℝ in Ioi 0, π / t ^ 2 * exp (-(π ^ 2) * 2 ^ 2 / t ^ 2) = 1 / 2 := by
  simpa [one_div] using boussinesq_uncut_frequency_profile (r := 2) (by norm_num)

open scoped FourierTransform in
example :
    let φ (x : ℂ) := Complex.exp (-(π : ℂ) * ‖x‖ ^ 2)
    (∫ x : ℂ, φ x * Complex.ofReal (‖x‖⁻¹)) =
      ∫ ξ : ℂ, 𝓕 φ ξ * Complex.ofReal (‖ξ‖⁻¹) := by
  let φ (x : ℂ) := Complex.exp (-(π : ℂ) * ‖x‖ ^ 2)
  have hInt : Integrable φ := by
    simpa [φ] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (b := (π : ℂ)) (by simpa using pi_pos) 0 0
  have hFourier : 𝓕 φ = φ := by
    funext ξ
    unfold φ
    rw [fourier_gaussian_innerProductSpace (by simpa using pi_pos) ξ]
    have hPi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    norm_num [Complex.finrank_real_complex, hPi, pow_two] <;>
      congr 1 <;> field_simp [hPi] <;> ring
  apply boussinesq_planar_kernel_weak_fourier (M := 1) (by unfold φ; fun_prop)
    hInt (by rwa [hFourier]) zero_le_one
  intro x
  rw [show ‖φ x‖ = exp (-π * ‖x‖ ^ 2) from by
    simp [φ, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _))
