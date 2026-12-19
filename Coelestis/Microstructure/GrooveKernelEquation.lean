import Coelestis.Microstructure.GrooveSchwartzMultiplier

/-!
# MK-22 · Fourier construction of the biharmonic kernel equation

The Schwartz Fourier transform exchanges the derivative in direction
one with a frequency multiplier. Expressing the third multiplier as
a scalar multiple of the first derivative gives the kernel equation
after transformation and projection onto the real part.
-/

set_option autoImplicit false
open Real MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap FourierTransform
namespace Coelestis.Microstructure

noncomputable def grooveFreq (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (-(2 * (π : ℂ) * Complex.I)) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x) f

noncomputable def grooveRealKernel (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℝ) :=
  (𝓕 f).postcompCLM Complex.reCLM

theorem groove_freq_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    grooveFreq f x = (-2 * (π : ℂ) * Complex.I * x) * f x := by
  calc
    grooveFreq f x = -(2 * (π : ℂ) * Complex.I) * (x • f x) := by
      unfold grooveFreq
      change -(2 * (π : ℂ) * Complex.I) *
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => y) f x) = _
      rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id']
    _ = _ := by
      rw [Complex.real_smul]
      ring

theorem groove_real_kernel_deriv (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (grooveRealKernel f) (grooveRealKernel (grooveFreq f) x) x := by
  have hinner : (fun y : ℝ => inner ℝ y (1 : ℝ)) = fun y => y := by
    funext y
    change 1 * y = y
    exact one_mul y
  have hFourier := SchwartzMap.lineDerivOp_fourier_eq f (1 : ℝ)
  change ∂_{(1 : ℝ)} (𝓕 f : 𝓢(ℝ, ℂ)) =
    𝓕 (-(2 * (π : ℂ) * Complex.I) • SchwartzMap.smulLeftCLM ℂ
      (fun y => inner ℝ y (1 : ℝ)) f) at hFourier
  rw [hinner] at hFourier
  have hAt := congrArg (fun g : 𝓢(ℝ, ℂ) => g x) hFourier
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] at hAt
  change deriv (𝓕 f : 𝓢(ℝ, ℂ)) x = (𝓕 (grooveFreq f) : 𝓢(ℝ, ℂ)) x at hAt
  have hD := (𝓕 f : 𝓢(ℝ, ℂ)).hasDerivAt x
  rw [hAt] at hD
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hD

theorem groove_fourier_ode (f : 𝓢(ℝ, ℂ))
    (hd : ∀ t : ℝ, HasDerivAt f (-4 * (2 * (π : ℂ))^4 * t^3 * f t) t)
    (x : ℝ) :
    HasDerivAt (deriv (deriv (grooveRealKernel f))) (x * grooveRealKernel f x / 4) x := by
  let z := 2 * (π : ℂ) * Complex.I
  let G := grooveFreq (grooveFreq (grooveFreq f))
  let D := ∂_{(1 : ℝ)} f
  have hz : z ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hD : D = (4*z) • G := by
    ext1 y
    change ∂_{(1 : ℝ)} f y = (4*z) * G y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, (hd y).deriv]
    have hI : Complex.I ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]
      norm_num
    calc
      _ = -4 * (2 * (π : ℂ)) ^ 4 * y ^ 3 * f y * Complex.I ^ 4 := by rw [hI, mul_one]
      _ = _ := by simp only [G, z, groove_freq_apply]; ring
  have hG : G = (4*z)⁻¹ • D := by
    rw [hD, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hz), one_smul]
  have hInner : (fun y : ℝ => inner ℝ y (1 : ℝ)) = fun y => y := by
    funext y
    change 1 * y = y
    exact one_mul y
  have hTransform : (𝓕 D : 𝓢(ℝ, ℂ)) x = z * x * (𝓕 f : 𝓢(ℝ, ℂ)) x := by
    unfold D
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    change z * SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => inner ℝ y (1 : ℝ)) (𝓕 f) x = _
    rw [hInner, SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
      Complex.real_smul]
    unfold z
    ring
  have hKernel : (𝓕 G : 𝓢(ℝ, ℂ)) x = ((x / 4 : ℝ) : ℂ) * (𝓕 f : 𝓢(ℝ, ℂ)) x := by
    calc
      _ = (4*z)⁻¹ * (𝓕 D : 𝓢(ℝ, ℂ)) x := by
        rw [hG, fourier_smul]
        rfl
      _ = _ := by
        rw [hTransform, Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp
  have hDerivative (g : 𝓢(ℝ, ℂ)) :
      deriv (grooveRealKernel g) = (grooveRealKernel (grooveFreq g) : ℝ → ℝ) :=
    funext fun y => (groove_real_kernel_deriv g y).deriv
  rw [hDerivative, hDerivative]
  refine (groove_real_kernel_deriv (grooveFreq (grooveFreq f)) x).congr_deriv ?_
  change ((𝓕 G : 𝓢(ℝ, ℂ)) x).re = x * ((𝓕 f : 𝓢(ℝ, ℂ)) x).re / 4
  rw [hKernel, Complex.re_ofReal_mul]
  ring

end Coelestis.Microstructure
