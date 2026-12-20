import CoelestisStatements.Plasma.LorentzianForcedResponse

/-!
# PL-08 · Density damping for arbitrary L¹ velocity perturbations

The causal sine kernel is integrable when a > 0. Its convolution with
any bounded continuous input decaying at +∞ also decays there. Free
streaming supplies such an input for every integrable initial velocity
profile by Riemann–Lebesgue. The kinetic conclusion is for a classical
mode in a Lorentzian equilibrium, without a prescribed shape or rate
of decay of the perturbation. Existence of the kinetic solution is not
asserted.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped FourierTransform Topology
namespace Coelestis.Plasma

theorem lorentzian_sine_memory_decay (a ω B : ℝ) (ha : 0 < a)
    (g : ℝ → ℂ) (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ B)
    (hlim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * g s)
      atTop (𝓝 0) := by
  let F (t u : ℝ) := (Ioc 0 t).indicator (fun u => lorentzianSineKernel a ω u * g (t-u)) u
  let envelope := (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-a*u) * B)
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hb 0)
  have domNonneg (u : ℝ) : 0 ≤ envelope u :=
    Set.indicator_nonneg (fun u _ => mul_nonneg (Real.exp_pos (-a*u)).le hB) u
  have integrable : Integrable envelope :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mul_const B)
  have measurable (t : ℝ) : AEStronglyMeasurable (F t) volume := by
    have continuous : Continuous (fun u => lorentzianSineKernel a ω u * g (t-u)) := by
      unfold lorentzianSineKernel
      fun_prop
    exact (continuous.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
  have sinBound (u : ℝ) : ‖lorentzianSineKernel a ω u‖ ≤ Real.exp (-a*u) := by
    simp only [lorentzianSineKernel, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have domination (t u : ℝ) : ‖F t u‖ ≤ envelope u := by
    by_cases hu : u ∈ Ioc 0 t
    · unfold F envelope
      rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Ioi 0 from hu.1), norm_mul]
      exact mul_le_mul (sinBound u) (hb _) (norm_nonneg _) (Real.exp_pos _).le
    · unfold F
      rw [indicator_of_notMem hu, norm_zero]
      exact domNonneg u
  have convergence (u : ℝ) : Tendsto (fun t => F t u) atTop (𝓝 0) := by
    rcases le_or_gt u 0 with outside | hu
    · have eqZero : (fun t => F t u) = fun _ => 0 := by
        funext t
        unfold F
        rw [indicator_of_notMem (show u ∉ Ioc 0 t from fun h => (not_lt_of_ge outside) h.1)]
      rw [eqZero]
      exact tendsto_const_nhds
    · have shift : Tendsto (fun t : ℝ => t - u) atTop atTop :=
        tendsto_atTop.2 fun b => (eventually_ge_atTop (b+u)).mono
          fun _ h => (le_sub_iff_add_le).mpr h
      have product := (hlim.comp shift).const_mul (lorentzianSineKernel a ω u)
      rw [mul_zero] at product
      refine product.congr' ((eventually_ge_atTop u).mono fun t ht => ?_)
      change _ = (Ioc 0 t).indicator (fun v => lorentzianSineKernel a ω v * g (t-v)) u
      exact (indicator_of_mem (show u ∈ Ioc 0 t from ⟨hu, ht⟩)
        (fun v => lorentzianSineKernel a ω v * g (t-v))).symm
  have result := tendsto_integral_filter_of_dominated_convergence (μ := volume) envelope
    (Eventually.of_forall measurable) (.of_forall (fun t => Eventually.of_forall (domination t)))
    integrable (Eventually.of_forall convergence)
  simp only [integral_zero] at result
  refine result.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
  rw [show F t = (Ioc 0 t).indicator (fun u => lorentzianSineKernel a ω u * g (t-u)) from rfl,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht]
  symm
  simpa using intervalIntegral.integral_comp_sub_left
    (fun u => lorentzianSineKernel a ω u * g (t-u)) (a := (0 : ℝ)) (b := t) t

theorem lorentzian_free_fourier (f : ℝ → ℂ) (k t : ℝ) :
    lorentzianFreeDensity f k t = 𝓕 f (k / (2*Real.pi) * t) := by
  rw [lorentzianFreeDensity, Real.fourier_real_eq_integral_exp_smul]
  have phase (v : ℝ) :
      -(Complex.I * k * t) * (v : ℂ) =
        -(2 * (Real.pi : ℂ) * (v : ℂ) * (↑(k / (2 * Real.pi) * t) : ℂ) * Complex.I) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    dsimp
    congr 2
    convert phase v using 1 <;> push_cast <;> ring

theorem lorentzian_free_vanishes (f : ℝ → ℂ) (k : ℝ) (hk : k ≠ 0) :
    Tendsto (lorentzianFreeDensity f k) atTop (𝓝 0) := by
  have nonzero : k / (2*Real.pi) ≠ 0 := div_ne_zero hk (by positivity)
  have frequencies : Tendsto (fun t : ℝ => k / (2*Real.pi) * t) atTop (cocompact ℝ) :=
    (tendsto_cocompact_mul_left₀ nonzero).mono_left
      (atTop_le_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ)
  exact ((Real.zero_at_infty_fourier f).comp frequencies).congr fun t =>
    (lorentzian_free_fourier f k t).symm

/-- At unit frequency the previously evaluated transform is nonzero.
Thus its integrand is integrable, and the phase has norm one. -/
theorem lorentzian_derivative_integrable (w : ℝ) (hw : 0 < w) :
    Integrable (lorentzianEquilibriumDerivative w) := by
  let phase (v : ℝ) := Complex.exp (-(Complex.I * (1 : ℝ) * (1 : ℝ)) * (v : ℂ))
  let slope := lorentzianEquilibriumDerivative w
  have nonzero : (∫ v, phase v * slope v) ≠ 0 := by
    intro zero
    change (∫ v : ℝ, Complex.exp (-(Complex.I * (1 : ℝ) * (1 : ℝ)) * (v : ℂ)) *
      lorentzianEquilibriumDerivative w v) = 0 at zero
    have transform := lorentzian_equilibrium_kinetic_memory w 1 1 1 hw one_ne_zero zero_le_one
    rw [zero, mul_zero] at transform
    simp [Real.exp_ne_zero] at transform
  have dampedIntegrable : Integrable (fun v => phase v * slope v) :=
    not_imp_comm.mp integral_undef nonzero
  have absolute (v : ℝ) : ‖phase v * slope v‖ = ‖slope v‖ := by
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have measurable : AEStronglyMeasurable slope volume := by
    apply Measurable.aestronglyMeasurable
    unfold slope lorentzianEquilibriumDerivative
    fun_prop
  apply dampedIntegrable.norm.mono' measurable
  exact Eventually.of_forall fun v => (absolute v).symm.le

theorem lorentzian_integrable_data_damping (f : ℝ → ℝ → ℂ) (w k ω : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (h₀ : Integrable (f 0))
    (hρ : Continuous (fun s : ℝ => ∫ v : ℝ, f s v))
    (hODE : ∀ v : ℝ, ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s) :
    Tendsto (fun t => ∫ v : ℝ, f t v) atTop (𝓝 0) := by
  let g := lorentzianFreeDensity (f 0) k
  have hg : Continuous g := by
    have hc : Continuous (𝓕 (f 0)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ h₀
    have he : g = fun t => 𝓕 (f 0) (k / (2*Real.pi) * t) :=
      funext (lorentzian_free_fourier _ _)
    rw [he]
    exact hc.comp (continuous_const.mul continuous_id)
  have hb (t : ℝ) : ‖g t‖ ≤ ∫ v, ‖f 0 v‖ := by
    unfold g
    rw [lorentzian_free_fourier]
    exact Real.norm_fourier_le_integral_norm _ _
  have hg0 := lorentzian_free_vanishes (f 0) k hk
  have hm := lorentzian_sine_memory_decay (w * |k|) ω _ (mul_pos hw (abs_pos.mpr hk))
    g hg hb hg0
  have formula (t : ℝ) (ht : 0 ≤ t) :
      (∫ v, f t v) = g t - (ω : ℂ) *
        ∫ s in (0 : ℝ)..t, lorentzianSineKernel (w * |k|) ω (t-s) * g s := by
    apply lorentzian_forced_response _ g (w * |k|) ω hρ hg _ t ht
    intro u hu
    apply lorentzian_kinetic_volterra f w k ω u hw hk hu hρ
    · intro v s hs
      exact hODE v s ((uIcc_of_le hu ▸ hs).1)
    · have continuousPhase : Continuous (fun v : ℝ =>
          Complex.exp (-(Complex.I * k * u) * (v : ℂ))) := by fun_prop
      have measurable := continuousPhase.aestronglyMeasurable.mul h₀.aestronglyMeasurable
      exact h₀.norm.mono' measurable (Eventually.of_forall fun v => by
        simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])
    · have continuousTime : Continuous (fun s : ℝ =>
          (-(ω : ℂ)^2 / (Complex.I * k)) * ∫ v : ℝ, f s v) := continuous_const.mul hρ
      let J := fun s : ℝ => (-(ω : ℂ)^2 / (Complex.I*k)) * ∫ v : ℝ, f s v
      let D := lorentzianEquilibriumDerivative w
      have timeIntegrable := (intervalIntegrable_iff.mp
        (continuousTime.intervalIntegrable (μ := volume) 0 u)).norm
      have spaceIntegrable := (lorentzian_derivative_integrable w hw).norm
      have measurableD : Measurable D := by unfold D lorentzianEquilibriumDerivative; fun_prop
      have phase : Measurable (fun p : ℝ × ℝ =>
          Complex.exp (-(Complex.I * k * ((u - p.1 : ℝ) : ℂ)) * (p.2 : ℂ))) := by fun_prop
      have time : Measurable J := continuousTime.measurable
      apply (timeIntegrable.mul_prod spaceIntegrable).mono'
        (phase.mul ((time.comp measurable_fst).mul (measurableD.comp measurable_snd))).aestronglyMeasurable
      exact Eventually.of_forall fun p => by
        simp [J, D, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have limit := hg0.sub (hm.const_mul (ω : ℂ))
  rw [mul_zero, sub_zero] at limit
  exact limit.congr' ((eventually_ge_atTop 0).mono fun t ht => (formula t ht).symm)

end Coelestis.Plasma
