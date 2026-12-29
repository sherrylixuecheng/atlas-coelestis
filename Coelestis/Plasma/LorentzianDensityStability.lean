import Coelestis.Plasma.LorentzianIntegrableDamping
import Coelestis.Plasma.LorentzianKineticReconstruction

/-!
# PL-08 · Stability of the Lorentzian density response in the initial velocity profile

For the causal density response of one linearized spatial Fourier mode, a Lorentzian equilibrium
of positive width gives a sine memory kernel with a decaying exponential envelope. Integrating
that envelope bounds the change in density at time `t` by the change in the free input on
`[0,t]`, times `1 + |ω|(1 − exp(−a t))/a`. The Fourier norm estimate bounds the free input change
by the `L¹` distance between initial velocity profiles. In the kinetic model `a = w |k| > 0`.

This result concerns the explicit density response of the existing linear Lorentzian model.
It does not estimate the full distribution in a velocity norm or cover other equilibria.
Landau's initial-value problem provides the background (1946).
Catalogue id PL-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- The explicit causal density response from the Lorentzian resolvent formula. -/
noncomputable def lorentzianCausalDensityResponse (a ω : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g t - (ω : ℂ) * (∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t - s) * g s)

/-- The response has a finite-time Lipschitz constant in the uniform free-input norm. -/
theorem lorentzian_causalDensityResponse_lipschitz (a ω B : ℝ) (ha : 0 < a)
    (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) (t : ℝ) (ht : 0 ≤ t)
    (hBound : ∀ s ∈ Icc 0 t, ‖g s - h s‖ ≤ B) :
    ‖lorentzianCausalDensityResponse a ω g t - lorentzianCausalDensityResponse a ω h t‖ ≤
      (1 + |ω| * ((1 - Real.exp (-a * t)) / a)) * B := by
  let K (s : ℝ) := lorentzianSineKernel a ω (t - s)
  let D (s : ℝ) := g s - h s
  have hK : Continuous K := by unfold K lorentzianSineKernel; fun_prop
  have hD : Continuous D := hg.sub hh
  have hEnvelope (s : ℝ) : ‖K s‖ ≤ Real.exp (-a * (t - s)) := by
    simp only [K, lorentzianSineKernel, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hPoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖K s * D s‖ ≤ B * Real.exp (-a * (t - s)) := by
    rw [norm_mul, mul_comm B]
    exact mul_le_mul (hEnvelope s) (hBound s hs) (norm_nonneg _) (Real.exp_pos _).le
  have hExpCont : Continuous (fun s : ℝ => Real.exp (-a * (t - s))) := by fun_prop
  have hExp (s : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-a * (t - x)) / a)
      (Real.exp (-a * (t - s))) s := by
    have hDerivative := ((((hasDerivAt_id' s).const_sub t).const_mul (-a)).exp).div_const a
    exact hDerivative.congr_deriv (by field_simp [ha.ne'] <;> ring)
  have hIntegral : (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s))) =
      (1 - Real.exp (-a * t)) / a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hExp s)
      (hExpCont.intervalIntegrable 0 t)]
    simp [sub_div]
  have hMemory : ‖∫ s in (0 : ℝ)..t, K s * D s‖ ≤ B * ((1 - Real.exp (-a * t)) / a) := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖K s * D s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, B * Real.exp (-a * (t - s)) :=
        intervalIntegral.integral_mono_on ht ((hK.mul hD).norm.intervalIntegrable 0 t)
          ((continuous_const.mul hExpCont).intervalIntegrable 0 t) hPoint
      _ = _ := by rw [intervalIntegral.integral_const_mul, hIntegral]
  have hSubtract : (∫ s in (0 : ℝ)..t, K s * g s) - (∫ s in (0 : ℝ)..t, K s * h s) =
      ∫ s in (0 : ℝ)..t, K s * D s := by
    have hKg : IntervalIntegrable (fun s => K s * g s) volume 0 t :=
      (hK.mul hg).intervalIntegrable 0 t
    have hKh : IntervalIntegrable (fun s => K s * h s) volume 0 t :=
      (hK.mul hh).intervalIntegrable 0 t
    calc
      _ = ∫ s in (0 : ℝ)..t, K s * g s - K s * h s :=
        (intervalIntegral.integral_sub hKg hKh).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s _
        exact (mul_sub (K s) (g s) (h s)).symm
  have hResponse : lorentzianCausalDensityResponse a ω g t - lorentzianCausalDensityResponse a ω h t =
      D t - (ω : ℂ) * ∫ s in (0 : ℝ)..t, K s * D s := by
    unfold lorentzianCausalDensityResponse
    change g t - (ω : ℂ) * (∫ s in (0 : ℝ)..t, K s * g s) -
      (h t - (ω : ℂ) * (∫ s in (0 : ℝ)..t, K s * h s)) = _
    rw [← hSubtract]
    unfold D
    ring
  rw [hResponse]
  calc
    _ ≤ ‖D t‖ + ‖(ω : ℂ) * (∫ s in (0 : ℝ)..t, K s * D s)‖ := norm_sub_le _ _
    _ ≤ B + |ω| * (B * ((1 - Real.exp (-a * t)) / a)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (hBound t ⟨ht, le_rfl⟩) (mul_le_mul_of_nonneg_left hMemory (abs_nonneg ω))
    _ = _ := by ring

/-- Integrable initial velocity profiles control the change in the Lorentzian density response. -/
theorem lorentzian_density_response_initial_l1 (f₀ f₁ : ℝ → ℂ) (w k ω : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (hf₀ : Integrable f₀) (hf₁ : Integrable f₁)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖lorentzianCausalDensityResponse (w * |k|) ω (lorentzianFreeDensity f₀ k) t -
      lorentzianCausalDensityResponse (w * |k|) ω (lorentzianFreeDensity f₁ k) t‖ ≤
      (1 + |ω| * ((1 - Real.exp (-(w * |k|) * t)) / (w * |k|))) * ∫ v, ‖f₀ v - f₁ v‖ := by
  refine lorentzian_causalDensityResponse_lipschitz (w * |k|) ω _ (mul_pos hw (abs_pos.mpr hk))
    (lorentzianFreeDensity f₀ k) (lorentzianFreeDensity f₁ k)
    (lorentzianFreeDensity_continuous f₀ k hf₀) (lorentzianFreeDensity_continuous f₁ k hf₁) t ht ?_
  intro s _
  let phase (v : ℝ) := Complex.exp (-(Complex.I * k * s) * (v : ℂ))
  have hPhase : Continuous phase := by unfold phase; fun_prop
  have hNorm (v : ℝ) : ‖phase v‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hInt (f : ℝ → ℂ) (hf : Integrable f) : Integrable (fun v => phase v * f v) := by
    refine hf.norm.mono' (hPhase.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun v => by rw [norm_mul, hNorm v, one_mul]
  have hDifference : lorentzianFreeDensity f₀ k s - lorentzianFreeDensity f₁ k s =
      lorentzianFreeDensity (f₀ - f₁) k s := by
    unfold lorentzianFreeDensity
    change (∫ v, phase v * f₀ v) - (∫ v, phase v * f₁ v) = ∫ v, phase v * (f₀ v - f₁ v)
    rw [← integral_sub (hInt f₀ hf₀) (hInt f₁ hf₁)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => (mul_sub _ _ _).symm
  rw [hDifference, lorentzian_free_fourier]
  exact Real.norm_fourier_le_integral_norm _ _

end Coelestis.Plasma
