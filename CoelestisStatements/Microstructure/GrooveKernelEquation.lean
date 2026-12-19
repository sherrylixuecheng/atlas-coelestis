import CoelestisStatements.Microstructure.GrooveSchwartzMultiplier

/-!
# MK-22 · Fourier construction of the biharmonic kernel equation

Multiplication by −2πiξ differentiates the transformed function.
Three applications turn the first-order equation of the quartic
multiplier into 4 K'''(x) = x K(x). Taking the real part preserves it.
-/

set_option autoImplicit false
open Real MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform
namespace Coelestis.Microstructure

noncomputable def grooveFreq (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (-(2 * (π : ℂ) * Complex.I)) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x) f

noncomputable def grooveRealKernel (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℝ) :=
  (𝓕 f).postcompCLM Complex.reCLM

theorem groove_freq_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    grooveFreq f x = (-2 * (π : ℂ) * Complex.I * x) * f x := by
  sorry

theorem groove_real_kernel_deriv (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (grooveRealKernel f) (grooveRealKernel (grooveFreq f) x) x := by
  sorry

theorem groove_fourier_ode (f : 𝓢(ℝ, ℂ))
    (hd : ∀ t : ℝ, HasDerivAt f (-4 * (2 * (π : ℂ))^4 * t^3 * f t) t)
    (x : ℝ) :
    HasDerivAt (deriv (deriv (grooveRealKernel f))) (x * grooveRealKernel f x / 4) x := by
  sorry

end Coelestis.Microstructure
