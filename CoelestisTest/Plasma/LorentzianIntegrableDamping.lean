import Coelestis.Plasma.LorentzianIntegrableDamping

open Coelestis.Plasma Filter MeasureTheory
open scoped Topology

example (f : ℝ → ℂ) : Tendsto (lorentzianFreeDensity f (-2)) atTop (𝓝 0) :=
  lorentzian_free_vanishes f _ (by norm_num)

example (f : ℝ → ℂ) (t : ℝ) : lorentzianFreeDensity f 0 t = ∫ v, f v := by
  simp [lorentzianFreeDensity]

example (a ω : ℝ) (ha : 0 < a) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * 0)
      atTop (𝓝 0) :=
  lorentzian_sine_memory_decay a ω 0 ha (fun _ => 0) continuous_const
    (by simp) tendsto_const_nhds

/-! PL-46 tests with non-zero data. -/

open scoped FourierTransform

/-- Memory decay for the non-zero input `g s = 1/(1 + s²)`, bounded by `1` and decaying. -/
example (a ω : ℝ) (ha : 0 < a) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t,
      lorentzianSineKernel a ω (t - s) * (((1 / (1 + s ^ 2) : ℝ)) : ℂ)) atTop (𝓝 0) := by
  have hpos : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  have hcont : Continuous fun s : ℝ => (((1 / (1 + s ^ 2) : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) hpos)
  refine lorentzian_sine_memory_decay a ω 1 ha _ hcont ?_ ?_
  · intro t
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity)
  · have h : Tendsto (fun s : ℝ => 1 / (1 + s ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at h2
    exact h2

/-- Gaussian initial velocity profile. -/
private noncomputable def gaussProfile (v : ℝ) : ℂ := ((Real.exp (-v ^ 2) : ℝ) : ℂ)

private lemma gaussProfile_integrable : Integrable gaussProfile := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at h
  exact h.ofReal

/-- The headline theorem applied to the free-streaming mode `f(s, v) = e^{-isv} e^{-v²}`
(`k = 1`, `ω = 0`, `w = 1`): a non-zero integrable perturbation whose density decays. -/
example : Tendsto (fun t : ℝ => ∫ v : ℝ,
    Complex.exp (-(Complex.I * (1 : ℝ) * t) * (v : ℂ)) * gaussProfile v) atTop (𝓝 0) := by
  refine lorentzian_integrable_data_damping
    (fun s v => Complex.exp (-(Complex.I * (1 : ℝ) * s) * (v : ℂ)) * gaussProfile v) 1 1 0
    one_pos one_ne_zero (by simpa using gaussProfile_integrable) ?_ ?_
  · have hc : Continuous (𝓕 gaussProfile) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ gaussProfile_integrable
    have he : (fun s : ℝ => ∫ v : ℝ,
        Complex.exp (-(Complex.I * (1 : ℝ) * s) * (v : ℂ)) * gaussProfile v) =
        fun s => 𝓕 gaussProfile (1 / (2 * Real.pi) * s) :=
      funext (lorentzian_free_fourier gaussProfile 1)
    rw [he]
    exact hc.comp (continuous_const.mul continuous_id)
  · intro v s _
    have h := ((((hasDerivAt_id s).ofReal_comp.const_mul (-(Complex.I * (1 : ℝ)))).mul_const
      (v : ℂ)).cexp).mul_const (gaussProfile v)
    convert h using 1
    · funext r
      simp only [id]
      ring_nf
    · simp
      ring
