import Coelestis.Microstructure.GrooveKernelProfile
import Mathlib

/-!
# MK-22 · Half-line mass and symmetry of the groove kernel

For an even Schwartz multiplier normalized to one at zero frequency,
Fourier inversion fixes the total mass of the real part of its transform.
The absolute-value change of variables gives half the total mass on
the positive half-line. Differentiating in the Fourier variable at zero
gives the integral of an odd first-moment integrand, which vanishes.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped FourierTransform SchwartzMap

namespace Coelestis.Microstructure

/-- The real transform of an even normalized multiplier has half-line
mass one half and zero derivative at the origin. -/
theorem groove_kernel_mass (f : 𝓢(ℝ, ℂ)) (h0 : f 0 = 1)
    (he : ∀ x : ℝ, f (-x) = f x) :
    let K := (𝓕 f).postcompCLM Complex.reCLM
    grooveTail K 0 = 1 / 2 ∧ deriv K 0 = 0 := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 f
  let K : 𝓢(ℝ, ℝ) := F.postcompCLM Complex.reCLM
  let reflection : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hinvariance (g : ℝ → ℂ) : (∫ y : ℝ, g (reflection y)) = ∫ y : ℝ, g y :=
    reflection.measurePreserving.integral_comp reflection.toHomeomorph.measurableEmbedding g
  have hTotalF : (∫ y : ℝ, F y) = 1 := calc
    _ = 𝓕⁻ (F : ℝ → ℂ) 0 := by
      rw [Real.fourierInv_eq]
      simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul]
    _ = f 0 := by
      simpa only [← SchwartzMap.fourierInv_coe, F] using
        congrArg (fun g : 𝓢(ℝ, ℂ) => g 0) (FourierTransform.fourierInv_fourier_eq f)
    _ = 1 := h0
  have hTotal : (∫ y : ℝ, K y) = 1 := by
    have h := congrArg Complex.re hTotalF
    change (Complex.reCLM (∫ y : ℝ, F y)) = 1 at h
    rw [← Complex.reCLM.integral_comp_comm F.integrable] at h
    exact h
  have hEvenF (x : ℝ) : F (-x) = F x := by
    change (𝓕 (f : ℝ → ℂ)) (reflection x) = (𝓕 (f : ℝ → ℂ)) x
    rw [← Real.fourier_comp_linearIsometry]
    exact congrFun (congrArg FourierTransform.fourier
      (show (f : ℝ → ℂ) ∘ reflection = f from funext he)) x
  have hAbs (x : ℝ) : K |x| = K x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      exact congrArg Complex.re (hEvenF x)
  have hHalf : grooveTail K 0 = 1 / 2 := by
    have hFold := integral_comp_abs (f := (K : ℝ → ℝ))
    simp only [hAbs, hTotal] at hFold
    change 1 = 2 * grooveTail K 0 at hFold
    linarith
  have hMoment : Integrable (fun x : ℝ => x • f x) := by
    simpa only [SchwartzMap.smulLeftCLM_apply Function.HasTemperateGrowth.id'] using
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x) f).integrable (μ := volume)
  let D : ℝ → ℂ := fun y => (-2 * (Real.pi : ℂ) * Complex.I * y) • f y
  have hOdd (y : ℝ) : D (reflection y) = -D y := by
    change (-2 * (Real.pi : ℂ) * Complex.I * ((-y : ℝ) : ℂ)) • f (-y) = _
    rw [he, Complex.ofReal_neg, mul_neg, neg_smul]
  have hIntZero : (∫ y : ℝ, D y) = 0 := by
    have h := hinvariance D
    simp only [hOdd, integral_neg] at h
    exact neg_eq_self.mp h
  have hZeroTransform : 𝓕 D 0 = 0 := by
    rw [Real.fourier_real_eq]
    simpa only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] using hIntZero
  have hDF := Real.hasDerivAt_fourier f.integrable hMoment (0 : ℝ)
  change HasDerivAt (𝓕 (f : ℝ → ℂ)) (𝓕 D 0) 0 at hDF
  rw [hZeroTransform] at hDF
  have hDK : HasDerivAt (K : ℝ → ℝ) 0 (0 : ℝ) := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hDF
    rw [map_zero] at h
    exact h
  exact ⟨hHalf, hDK.deriv⟩

end Coelestis.Microstructure
