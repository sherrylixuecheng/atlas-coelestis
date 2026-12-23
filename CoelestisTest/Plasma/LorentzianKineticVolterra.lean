import Coelestis.Plasma.LorentzianKineticVolterra
import Coelestis.Plasma.LorentzianIntegrableDamping

/-! Non-vacuity and a zero-signal check for PL-08. -/

set_option autoImplicit false

open MeasureTheory

namespace CoelestisTest.Plasma

open Coelestis.Plasma
open scoped FourierTransform

example (k t : ℝ) : lorentzianFreeDensity (fun _ => 0) k t = 0 := by
  simp [lorentzianFreeDensity]

example :
    (∫ _ : ℝ, (0 : ℂ)) = lorentzianFreeDensity (fun _ => 0) 1 1 +
      ∫ s in (0 : ℝ)..1, ((-(1 : ℂ) ^ 2) * ((1 - s : ℝ) : ℂ) *
        (Real.exp (-(1 * |(1 : ℝ)|) * (1 - s)) : ℂ)) * (∫ _ : ℝ, (0 : ℂ)) := by
  apply lorentzian_kinetic_volterra (fun _ _ => 0) 1 1 1 1
  · norm_num
  · norm_num
  · norm_num
  · simpa only [integral_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · intro v s _
    simpa using (hasDerivAt_const s (0 : ℂ))
  · simp
  · simp

/-! PL-62 with a non-zero distribution: the free-streaming Gaussian mode
`f(s, v) = e^{-isv} e^{-v²}` (`k = 1`, decoupled field `ω = 0`). -/

private noncomputable def gaussF (v : ℝ) : ℂ := ((Real.exp (-v ^ 2) : ℝ) : ℂ)

private lemma gaussF_integrable : Integrable gaussF := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at h
  exact h.ofReal

private lemma phase_gauss_integrable (c : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (-(Complex.I * c) * (v : ℂ)) * gaussF v) := by
  refine gaussF_integrable.bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop :
      Continuous fun v : ℝ => Complex.exp (-(Complex.I * c) * (v : ℂ))))
    (Filter.Eventually.of_forall fun v => ?_)
  rw [show -(Complex.I * c) * (v : ℂ) = ((-(c * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

example (t : ℝ) (ht : 0 ≤ t) :
    (∫ v : ℝ, Complex.exp (-(Complex.I * (1 : ℝ) * t) * (v : ℂ)) * gaussF v) =
      lorentzianFreeDensity (fun v => Complex.exp (-(Complex.I * (1 : ℝ) * (0 : ℝ)) * (v : ℂ)) *
        gaussF v) 1 t +
      ∫ s in (0 : ℝ)..t, ((-((0 : ℝ) : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
        (Real.exp (-(1 * |(1 : ℝ)|) * (t - s)) : ℂ)) *
        (∫ v : ℝ, Complex.exp (-(Complex.I * (1 : ℝ) * s) * (v : ℂ)) * gaussF v) := by
  apply lorentzian_kinetic_volterra
    (fun s v => Complex.exp (-(Complex.I * (1 : ℝ) * s) * (v : ℂ)) * gaussF v) 1 1 0 t
    one_pos one_ne_zero ht
  · have hc : Continuous (𝓕 gaussF) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ gaussF_integrable
    have he : (fun s : ℝ => ∫ v : ℝ,
        Complex.exp (-(Complex.I * (1 : ℝ) * s) * (v : ℂ)) * gaussF v) =
        fun s => 𝓕 gaussF (1 / (2 * Real.pi) * s) :=
      funext (lorentzian_free_fourier gaussF 1)
    rw [he]
    exact hc.comp (continuous_const.mul continuous_id)
  · intro v s _
    have h := ((((hasDerivAt_id s).ofReal_comp.const_mul (-(Complex.I * (1 : ℝ)))).mul_const
      (v : ℂ)).cexp).mul_const (gaussF v)
    convert h using 1
    · funext r
      simp only [id]
      ring_nf
    · simp
      ring
  · simpa using phase_gauss_integrable (1 * t)
  · simp

end CoelestisTest.Plasma
