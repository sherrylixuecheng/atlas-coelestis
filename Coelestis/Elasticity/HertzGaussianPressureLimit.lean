import Coelestis.Elasticity.BoussinesqNormalSuperposition
import Coelestis.Elasticity.HertzUnilateralContact
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

/-!
# EA-22 · Gaussian pressure regularization of the Hertz surface response

The normalized Gaussian π c exp(-π² c ‖x‖²) narrows as c → ∞. Convolution with it
preserves a nonnegative load, the same bound on pressure and integrability. Its Fourier
multiplier is exp(-‖ξ‖²/c), so each finite positive regularization has integrable
Fourier transform. No unweighted Fourier-integrability assumption is made on the original
pressure.

For bounded continuous nonnegative integrable pressure, the approximate identity gives
pointwise convergence. Load conservation and convergence of the minimum with the original
pressure then give convergence in L¹. Locally the inverse-distance response converges by
bounded domination by the integrable planar singularity. Away from the observation point
the kernel is bounded, so convergence follows from L¹. In particular, the actual Hertz
pressure, with its square-root contact edge, has its normal surface response as the limit
of genuine inward-mode surface superpositions of Gaussian-regularized pressures.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter ContinuumMechanics.Contact
open scoped FourierTransform Topology Convolution

namespace Coelestis.Elasticity

/-- Unit-mass plane Gaussian for a positive parameter. -/
noncomputable def hertzPressureGaussian (c : ℝ) (x : ℂ) : ℝ :=
  π * c * exp (-(π ^ 2 * c) * ‖x‖ ^ 2)

/-- Regularize a pressure by convolution with the unit-mass Gaussian. -/
noncomputable def hertzGaussianPressure (c : ℝ) (p : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∫ y : ℂ, hertzPressureGaussian c y * p (x - y)

/-- The planar pressure Gaussian has unit mass at positive parameter. -/
theorem hertz_gaussian_mass {c : ℝ} (hc : 0 < c) :
    (∫ x : ℂ, hertzPressureGaussian c x) = 1 := by
  unfold hertzPressureGaussian
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm
    (by positivity : 0 < π ^ 2 * c), Complex.finrank_real_complex]
  norm_num <;> field_simp [pi_ne_zero, hc.ne'] <;> ring

private lemma hertz_gaussian_fourier {c : ℝ} (hc : 0 < c) (ξ : ℂ) :
    𝓕 (fun x => Complex.ofReal (hertzPressureGaussian c x)) ξ =
      Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) := by
  let b : ℝ := π ^ 2 * c
  have hb : 0 < (b : ℂ).re := by
    rw [Complex.ofReal_re]
    unfold b
    positivity
  have hGaussian :
      (fun x => Complex.ofReal (hertzPressureGaussian c x)) =
        (↑(π * c) : ℂ) • (fun x : ℂ => Complex.exp (-(b : ℂ) * ‖x‖ ^ 2)) := by
    funext x
    simp only [hertzPressureGaussian, b, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Pi.smul_apply, smul_eq_mul]
  have hFourier := fourier_gaussian_innerProductSpace hb ξ
  rw [Complex.finrank_real_complex] at hFourier
  norm_num at hFourier
  rw [hGaussian]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ)
    ((↑(π * c) : ℂ) • (fun x : ℂ => Complex.exp (-(b : ℂ) * ‖x‖ ^ 2))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, smul_eq_mul]
  change (↑(π * c) : ℂ) * 𝓕 (fun x : ℂ => Complex.exp (-(b : ℂ) * ‖x‖ ^ 2)) ξ = _
  simp_rw [neg_mul]
  rw [hFourier, ← mul_assoc]
  have hPrefactor : (↑(π * c) : ℂ) * (π / (b : ℂ)) = 1 := by
    unfold b
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.ofReal_ne_zero.mpr hc.ne'] <;> ring
  rw [hPrefactor, one_mul, Complex.ofReal_exp]
  congr 1
  unfold b
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.ofReal_ne_zero.mpr hc.ne'] <;> ring

/-- Gaussian smoothing preserves load and pressure bounds, and its Fourier transform
is the Gaussian-damped original spectrum. -/
theorem hertz_gaussian_pressure_properties {p : ℂ → ℝ} (hp : Measurable p) (hpInt : Integrable p)
    {M c : ℝ} (hc : 0 < c) (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) :
    Measurable (hertzGaussianPressure c p) ∧ Integrable (hertzGaussianPressure c p) ∧
      (∫ x, hertzGaussianPressure c p x) = (∫ x, p x) ∧
      (∀ x, 0 ≤ hertzGaussianPressure c p x ∧ hertzGaussianPressure c p x ≤ M) ∧
      Integrable (𝓕 (fun x => Complex.ofReal (hertzGaussianPressure c p x))) ∧
      ∀ ξ : ℂ, 𝓕 (fun x => Complex.ofReal (hertzGaussianPressure c p x)) ξ =
        Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * 𝓕 (fun x => Complex.ofReal (p x)) ξ := by
  let G := hertzPressureGaussian c
  let s := hertzGaussianPressure c p
  let pc := fun y : ℂ => Complex.ofReal (p y)
  let Gc := fun y : ℂ => Complex.ofReal (G y)
  have hGNN (y : ℂ) : 0 ≤ G y := by unfold G hertzPressureGaussian; positivity
  have hGMeas : Measurable G := by unfold G hertzPressureGaussian; fun_prop
  have hGInt : Integrable G := Integrable.of_integral_ne_zero
    ((hertz_gaussian_mass hc).trans_ne one_ne_zero)
  have hSMeas : Measurable s := by
    have hJoint : Measurable (fun z : ℂ × ℂ => G z.2 * p (z.1 - z.2)) := by fun_prop
    exact hJoint.stronglyMeasurable.integral_prod_right'.measurable
  have hSInt : Integrable s := hGInt.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hpInt
  have hMass : (∫ x, s x) = (∫ x, p x) := by
    have hConv := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hGInt hpInt
    simpa only [s, hertzGaussianPressure, convolution_def, G, hertz_gaussian_mass hc,
      ContinuousLinearMap.mul_apply', one_mul] using hConv
  have hSBounds (x : ℂ) : 0 ≤ s x ∧ s x ≤ M := by
    have hM : 0 ≤ M := (hBounds 0).1.trans (hBounds 0).2
    have hIntX : Integrable (fun y => G y * p (x - y)) := by
      refine (hGInt.mul_const M).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hGNN y) (hBounds (x - y)).1)]
      exact mul_le_mul_of_nonneg_left (hBounds _).2 (hGNN y)
    refine ⟨integral_nonneg fun y => mul_nonneg (hGNN y) (hBounds (x - y)).1, ?_⟩
    calc
      s x ≤ ∫ y, G y * M :=
        integral_mono hIntX (hGInt.mul_const M) fun y =>
          mul_le_mul_of_nonneg_left (hBounds _).2 (hGNN y)
      _ = M := by rw [integral_mul_const]; simp [G, hertz_gaussian_mass hc]
  have hpcInt : Integrable pc := hpInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hp).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [show ‖pc y‖ = ‖p y‖ by simp [pc, Complex.norm_real]])
  have hGcInt : Integrable Gc := hGInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hGMeas).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [show ‖Gc y‖ = ‖G y‖ by simp [Gc, Complex.norm_real]])
  have hFourier (ξ : ℂ) : 𝓕 (fun x => Complex.ofReal (s x)) ξ =
      Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * 𝓕 pc ξ := by
    have hConv : (fun x => Complex.ofReal (s x)) = Gc ⋆[ContinuousLinearMap.mul ℂ ℂ] pc := by
      funext x
      simp only [s, hertzGaussianPressure, ← integral_complex_ofReal, Complex.ofReal_mul,
        convolution_def, ContinuousLinearMap.mul_apply', Gc, G, pc]
    rw [hConv, Real.fourier_mul_convolution_eq hGcInt hpcInt ξ, hertz_gaussian_fourier hc ξ]
  have hFMeas : Measurable (𝓕 pc) := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hpcInt).measurable
  have hFInt : Integrable (𝓕 (fun x => Complex.ofReal (s x))) := by
    have hDecay : Integrable (fun ξ : ℂ => exp (-‖ξ‖ ^ 2 / c)) := by
      have hGaussian := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := ℂ) (b := ((c⁻¹ : ℝ) : ℂ)) (by simpa only [Complex.ofReal_re] using inv_pos.mpr hc)
        0 0).norm
      convert hGaussian using 2 with ξ
      rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.norm_of_nonneg (exp_pos _).le]
      congr 1
      ring
    let N := ∫ y : ℂ, ‖pc y‖
    have hEq : 𝓕 (fun x => Complex.ofReal (s x)) =
        fun ξ : ℂ => Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * 𝓕 pc ξ := funext hFourier
    rw [hEq]
    refine (hDecay.mul_const N).mono'
      ((Complex.continuous_ofReal.measurable.comp (by fun_prop)).mul hFMeas).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm pc ξ) (exp_pos _).le
  exact ⟨hSMeas, hSInt, hMass, hSBounds, hFInt, hFourier⟩

/-- Pointwise convergence of normalized Gaussian smoothing at a continuous pressure. -/
theorem hertz_gaussian_pressure_pointwise_limit {p : ℂ → ℝ} (hp : Continuous p)
    (hpInt : Integrable p) (x : ℂ) :
    Tendsto (fun c : ℝ => hertzGaussianPressure c p x) atTop (𝓝 (p x)) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  have hpc : Continuous pc := Complex.continuous_ofReal.comp hp
  have hpcInt : Integrable pc := hpInt.norm.mono' hpc.measurable.aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have h := Real.tendsto_integral_gaussian_smul' hpcInt (v := x) hpc.continuousAt
  have hEntry (c : ℝ) :
      (∫ y : ℂ, ((π * c : ℂ) ^ (Module.finrank ℝ ℂ / 2 : ℂ) *
          Complex.exp (-π ^ 2 * c * ‖x - y‖ ^ 2)) • pc y) =
        Complex.ofReal (hertzGaussianPressure c p x) := by
    unfold hertzGaussianPressure
    rw [← integral_complex_ofReal]
    calc
      (∫ y : ℂ, ((π * c : ℂ) ^ (Module.finrank ℝ ℂ / 2 : ℂ) *
          Complex.exp (-π ^ 2 * c * ‖x - y‖ ^ 2)) • pc y) =
        ∫ y : ℂ, Complex.ofReal (hertzPressureGaussian c (x - y) * p y) := by
          apply integral_congr_ae
          refine ae_of_all _ fun y => ?_
          simp only [Complex.finrank_real_complex, Nat.cast_ofNat,
            div_self (show (2 : ℂ) ≠ 0 by norm_num), Complex.cpow_one, smul_eq_mul,
            pc, hertzPressureGaussian, Complex.ofReal_mul, Complex.ofReal_exp,
            Complex.ofReal_neg, Complex.ofReal_pow, neg_mul]
      _ = ∫ y : ℂ, Complex.ofReal (hertzPressureGaussian c y * p (x - y)) := by
        simpa only [sub_sub_self] using
          (integral_sub_left_eq_self
            (fun y : ℂ => Complex.ofReal (hertzPressureGaussian c y * p (x - y))) volume x)
  simp_rw [hEntry] at h
  exact (Complex.continuous_re.tendsto (pc x)).comp h

private lemma gaussian_pressure_L1_limit {p : ℂ → ℝ} (hp : Continuous p)
    (hpInt : Integrable p) {M : ℝ} (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) :
    Tendsto (fun c : ℝ => ∫ y : ℂ, |hertzGaussianPressure c p y - p y|) atTop (𝓝 0) := by
  let s := fun c => hertzGaussianPressure c p
  let m := fun c y => min (s c y) (p y)
  let P := ∫ y : ℂ, p y
  have hS (c : ℝ) (hc : 0 < c) := hertz_gaussian_pressure_properties hp.measurable hpInt hc hBounds
  have hMMeas (c : ℝ) (hc : 0 < c) : Measurable (m c) :=
    (hS c hc).1.min hp.measurable
  have hBound (c : ℝ) (hc : 0 < c) (y : ℂ) : ‖m c y‖ ≤ p y := by
    rw [Real.norm_of_nonneg (le_min ((hS c hc).2.2.2.1 y).1 (hBounds y).1)]
    exact min_le_right _ _
  have hMinInt (c : ℝ) (hc : 0 < c) : Integrable (m c) :=
    hpInt.mono' (hMMeas c hc).aestronglyMeasurable (ae_of_all _ (hBound c hc))
  have hMinLim : Tendsto (fun c : ℝ => ∫ y : ℂ, m c y) atTop (𝓝 P) := by
    apply tendsto_integral_filter_of_dominated_convergence p
      ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => (hMMeas c hc).aestronglyMeasurable)
      ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => ae_of_all _ (hBound c hc)) hpInt
    exact ae_of_all _ fun y => by
      simpa only [m, min_self] using
        (hertz_gaussian_pressure_pointwise_limit hp hpInt y).min
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => p y) atTop (𝓝 (p y)))
  have hLimit := (tendsto_const_nhds (x := 2 * P)).sub (hMinLim.const_mul 2)
  rw [sub_self] at hLimit
  apply hLimit.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  change 2 * P - 2 * (∫ y : ℂ, m c y) = ∫ y : ℂ, |s c y - p y|
  have hExpand (y : ℂ) : |s c y - p y| = (s c y + p y) - 2 * m c y := by
    rcases le_total (s c y) (p y) with h | h
    · rw [show m c y = s c y from min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [show m c y = p y from min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [hExpand]
  have hSum : Integrable (fun y => s c y + p y) := (hS c hc).2.1.add hpInt
  have hDbl : Integrable (fun y => 2 * m c y) := (hMinInt c hc).const_mul 2
  rw [integral_sub hSum hDbl, integral_const_mul, integral_add (hS c hc).2.1 hpInt]
  rw [show (∫ y : ℂ, s c y) = P from (hS c hc).2.2.1]
  ring

/-- Convergence of the regularized inverse-distance response at each surface point. -/
theorem hertz_gaussian_response_limit {p : ℂ → ℝ} (hp : Continuous p) (hpInt : Integrable p)
    {M : ℝ} (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) (x : ℂ) :
    Tendsto (fun c : ℝ => ∫ y : ℂ, hertzGaussianPressure c p y * ‖y - x‖⁻¹) atTop
      (𝓝 (∫ y : ℂ, p y * ‖y - x‖⁻¹)) := by
  let s := fun c => hertzGaussianPressure c p
  let K₁ := fun y : ℂ => (Metric.ball (0 : ℂ) 1).indicator (fun z : ℂ => ‖z‖⁻¹) (y - x)
  let K₂ := fun y : ℂ => ‖y - x‖⁻¹ - K₁ y
  have hK₁Int : Integrable K₁ := by
    simpa only [K₁, sub_eq_add_neg] using boussinesq_inverse_radius_unit_integrable.comp_add_right (-x)
  have hK₁NN (y : ℂ) : 0 ≤ K₁ y := by
    unfold K₁
    exact indicator_nonneg (fun z _ => inv_nonneg.mpr (norm_nonneg z)) _
  have hK₁Meas : Measurable K₁ := by
    let k : ℂ → ℝ := fun z => ‖z‖⁻¹
    have hk : Measurable k := by unfold k; fun_prop
    exact (hk.indicator measurableSet_ball).comp (measurable_id.sub measurable_const)
  have hK₂Meas : Measurable K₂ := by unfold K₂; fun_prop
  have hK₂Range (y : ℂ) : 0 ≤ K₂ y ∧ K₂ y ≤ 1 := by
    by_cases hy : y - x ∈ Metric.ball (0 : ℂ) 1
    · simp [K₂, K₁, indicator_of_mem hy]
    · have hRadius : 1 ≤ ‖y - x‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      simp only [K₂, K₁, indicator_of_notMem hy, sub_zero]
      exact ⟨inv_nonneg.mpr (norm_nonneg _), inv_le_one_of_one_le₀ hRadius⟩
  have hNearBound {f : ℂ → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ M) (y : ℂ) :
      ‖f y * K₁ y‖ ≤ M * K₁ y := by
    rw [Real.norm_of_nonneg (mul_nonneg (hf y).1 (hK₁NN y))]
    exact mul_le_mul_of_nonneg_right (hf y).2 (hK₁NN y)
  have hFarInt {f : ℂ → ℝ} (hf : Measurable f) (hfInt : Integrable f) :
      Integrable (fun y => f y * K₂ y) := by
    refine hfInt.norm.mono' (hf.mul hK₂Meas).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK₂Range y).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hK₂Range y).2
  have hSum {f : ℂ → ℝ} (hf : Measurable f) (hfInt : Integrable f)
      (hfBounds : ∀ y, 0 ≤ f y ∧ f y ≤ M) :
      (∫ y, f y * K₁ y) + (∫ y, f y * K₂ y) = ∫ y, f y * ‖y - x‖⁻¹ := by
    have hNearInt : Integrable (fun y => f y * K₁ y) := (hK₁Int.const_mul M).mono'
      (hf.mul hK₁Meas).aestronglyMeasurable (ae_of_all _ (hNearBound hfBounds))
    rw [← integral_add hNearInt (hFarInt hf hfInt)]
    congr 1
    funext y
    unfold K₂
    ring
  have hS (c : ℝ) (hc : 0 < c) := hertz_gaussian_pressure_properties hp.measurable hpInt hc hBounds
  have hNearLim : Tendsto (fun c : ℝ => ∫ y, s c y * K₁ y) atTop (𝓝 (∫ y, p y * K₁ y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => M * K₁ y)
      ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => ((hS c hc).1.mul hK₁Meas).aestronglyMeasurable)
      ((eventually_gt_atTop (0 : ℝ)).mono fun c hc =>
        ae_of_all _ (hNearBound (hS c hc).2.2.2.1))
      (hK₁Int.const_mul M)
    exact ae_of_all _ fun y => (hertz_gaussian_pressure_pointwise_limit hp hpInt y).mul_const (K₁ y)
  have hFarLim : Tendsto (fun c : ℝ => ∫ y, (s c y - p y) * K₂ y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (gaussian_pressure_L1_limit hp hpInt hBounds)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    apply norm_integral_le_of_norm_le (((hS c hc).2.1.sub hpInt).norm)
    exact ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_of_nonneg (hK₂Range y).1, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hK₂Range y).2
  have hLim := hNearLim.add (hFarLim.add (tendsto_const_nhds (x := ∫ y, p y * K₂ y)))
  rw [zero_add, hSum hp.measurable hpInt hBounds] at hLim
  apply hLim.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  change (∫ y, s c y * K₁ y) + ((∫ y, (s c y - p y) * K₂ y) + ∫ y, p y * K₂ y) = _
  simp_rw [sub_mul]
  rw [integral_sub (hFarInt (hS c hc).1 (hS c hc).2.1) (hFarInt hp.measurable hpInt),
    sub_add_cancel, hSum (hS c hc).1 (hS c hc).2.1 (hS c hc).2.2.2.1]

/-- The actual square-root Hertz pressure has its inward surface displacement as the
Gaussian limit of the normal-mode surface syntheses. -/
theorem hertz_pressure_surface_superposition_limit {F R Eeff lam μ E ν : ℝ}
    (hF : 0 < F) (hR : 0 < R) (hEff : 0 < Eeff) (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hE : 0 < E)
    (hYoung : E = 2 * μ * (1 + ν)) (hLame : (1 - 2 * ν) * lam = 2 * μ * ν) (x : ℂ) :
    let a := contactRadius F R Eeff
    let p₀ := maxPressure F R Eeff
    let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
    Tendsto (fun c : ℝ =>
      boussinesqInwardSuperposition lam μ (hertzGaussianPressure c p) x 0) atTop
      (𝓝 (Complex.ofReal ((1 - ν ^ 2) / (π * E) * hertzSurfacePotential p₀ a x))) := by
  let a := contactRadius F R Eeff
  let p₀ := maxPressure F R Eeff
  let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
  let A := (1 - ν ^ 2) / (π * E)
  have ha : 0 < a := contactRadius_pos hF hR hEff
  have hp₀ : 0 < p₀ := by change 0 < 3 * F / (2 * π * a ^ 2); positivity
  have hp : Continuous p := by unfold p hertzPressure; fun_prop
  have hLoad : (∫ y : ℂ, p y) = F :=
    (hertz_parabolic_unilateral_solution hF hR hEff).1
  have hpInt : Integrable p := Integrable.of_integral_ne_zero (hLoad.trans_ne hF.ne')
  have hBounds (y : ℂ) : 0 ≤ p y ∧ p y ≤ p₀ := by
    have hSqrt : √(1 - (y.re ^ 2 + y.im ^ 2) / a ^ 2) ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      nlinarith [show 0 ≤ (y.re ^ 2 + y.im ^ 2) / a ^ 2 by positivity]
    exact ⟨mul_nonneg hp₀.le (sqrt_nonneg _), mul_le_of_le_one_right hp₀.le hSqrt⟩
  have hPotential : (∫ y : ℂ, p y * ‖y - x‖⁻¹) = hertzSurfacePotential p₀ a x := by
    unfold hertzSurfacePotential
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [Complex.sq_norm]
      simp only [p, hertzPressure, Complex.normSq_apply, div_eq_mul_inv, pow_two]
  have h := (hertz_gaussian_response_limit hp hpInt hBounds x).const_mul A
  rw [hPotential] at h
  apply ((Complex.continuous_ofReal.tendsto _).comp h).congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  obtain ⟨hSMeas, hSInt, _, hSBounds, hSFInt, _⟩ :=
    hertz_gaussian_pressure_properties hp.measurable hpInt hc hBounds
  have hTrace := boussinesq_inward_superposition_trace hμ hLamμ hE hYoung hLame
    hSMeas hSInt hSFInt hp₀.le
    (fun y => by simpa only [abs_of_nonneg (hSBounds y).1] using (hSBounds y).2) x
  exact hTrace.2.1.symm

end Coelestis.Elasticity
