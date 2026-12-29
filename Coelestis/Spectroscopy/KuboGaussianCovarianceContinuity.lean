import Coelestis.Spectroscopy.KuboGaussianCovarianceLineShape

/-!
# SP-13 · Continuity of a Gaussian stationary covariance from continuous paths

**Theory.** For a centered Gaussian process `X` with continuous sample paths and
stationary covariance `E[X(u) X(v)] = C(v - u)`, the covariance function `C` is
continuous. Hence Kubo's Gaussian dephasing formula
`E[exp(i ∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)` (`kubo_gaussian_increment_dephasing`) and its line-shape
consequences hold without assuming continuity of `C`.

**Setting.** Probability space `(Ω, P)`; `X ω u` a real Gaussian process in Mathlib's
sense, centered, with continuous paths, covariance a function of the lag. No continuity,
evenness or boundedness of `C` is assumed.

**Proof sketch.** Fix `h`. For each `x`, `W_x = X(0) + X(x)` is a centered Gaussian
variable (a sum of two coordinates of a Gaussian process) with variance `2C(0) + 2C(x)`,
so `E exp(iW_x) = exp(-(C(0) + C(x)))`. As `x → h`, `W_x → W_h` pointwise by path
continuity, and `|exp(iW_x)| = 1`, so dominated convergence gives convergence of the
characteristic values. Taking real parts and the logarithm gives `C(x) → C(h)`. (This is
the mechanism by which almost-sure convergence of Gaussian variables forces convergence
of their second moments; only the characteristic function at `1` is needed.)

**Not covered.** Non-Gaussian processes (continuity of paths alone does not give
continuity of the covariance without uniform integrability); noncentered processes.

Catalogue: SP-13 (parent), SP-13.12–SP-13.14; removes the hypothesis `hC` of
`kubo_gaussian_increment_dephasing`, SP-13.7 and SP-13.8.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- Characteristic function at one of a centered real Gaussian variable. -/
private lemma integral_exp_I_of_centered_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : HasGaussianLaw Y P)
    (hMean : (∫ ω, Y ω ∂P) = 0) :
    (∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂P) = (Real.exp (-(Var[Y; P] / 2)) : ℂ) := by
  have hLaw : HasLaw Y (gaussianReal (∫ ω, Y ω ∂P) (Var[Y; P]).toNNReal) P :=
    ⟨hY.aemeasurable, hY.map_eq_gaussianReal⟩
  change complexMGF Y P Complex.I = _
  rw [complexMGF_gaussianReal hLaw, hMean, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.I_sq,
    Real.coe_toNNReal', max_eq_left (variance_nonneg Y P)]
  push_cast
  ring

/-- **Continuity of the covariance of a continuous stationary Gaussian process.** For a
centered Gaussian process with continuous sample paths whose covariance depends only on
the lag, `E[X(u) X(v)] = C(v - u)`, the function `C` is continuous. -/
theorem gaussian_stationary_covariance_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (C : ℝ → ℝ)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u)) :
    Continuous C := by
  have hL2 : ∀ u, MemLp (fun ω => X ω u) 2 P := fun u => (hX.hasGaussianLaw_eval u).memLp_two
  have hGauss : ∀ x, HasGaussianLaw (fun ω => X ω 0 + X ω x) P := fun x =>
    hX.hasGaussianLaw_fun_add (s := 0) (t := x)
  have hMean : ∀ x, (∫ ω, (X ω 0 + X ω x) ∂P) = 0 := by
    intro x
    rw [integral_add ((hL2 0).integrable one_le_two) ((hL2 x).integrable one_le_two),
      hCenter, hCenter, add_zero]
  have hI : ∀ u v, Integrable (fun ω => X ω u * X ω v) P := fun u v =>
    (hL2 u).integrable_mul (hL2 v)
  have hVar : ∀ x, Var[fun ω => X ω 0 + X ω x; P] = 2 * C 0 + 2 * C x := by
    intro x
    rw [variance_eq_integral (hGauss x).aemeasurable, hMean x]
    have hpt : (fun ω => (X ω 0 + X ω x - 0) ^ 2) = fun ω =>
        X ω 0 * X ω 0 + 2 * (X ω 0 * X ω x) + X ω x * X ω x := by
      funext ω; ring
    have h1 : Integrable (fun ω => X ω 0 * X ω 0 + 2 * (X ω 0 * X ω x)) P :=
      (hI 0 0).add ((hI 0 x).const_mul 2)
    have h2 : Integrable (fun ω => 2 * (X ω 0 * X ω x)) P := (hI 0 x).const_mul 2
    rw [hpt, integral_add h1 (hI x x), integral_add (hI 0 0) h2, integral_const_mul,
      hCov, hCov, hCov]
    simp only [sub_self, sub_zero]
    ring
  have hChar : ∀ x, (∫ ω, Complex.exp (Complex.I * ((X ω 0 + X ω x : ℝ) : ℂ)) ∂P) =
      (Real.exp (-(C 0 + C x)) : ℂ) := by
    intro x
    rw [integral_exp_I_of_centered_gaussian P _ (hGauss x) (hMean x), hVar x]
    congr 3
    ring
  rw [continuous_iff_continuousAt]
  intro h
  have hPhase : Continuous (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) := by fun_prop
  have hLim : Tendsto (fun x => ∫ ω, Complex.exp (Complex.I * ((X ω 0 + X ω x : ℝ) : ℂ)) ∂P)
      (𝓝 h) (𝓝 (∫ ω, Complex.exp (Complex.I * ((X ω 0 + X ω h : ℝ) : ℂ)) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun x =>
        hPhase.comp_aestronglyMeasurable (hGauss x).aemeasurable.aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun ω => ?_)
      (integrable_const 1) (Eventually.of_forall fun ω => ?_)
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · exact (hPhase.tendsto _).comp (tendsto_const_nhds.add ((hCont ω).tendsto h))
  simp_rw [hChar] at hLim
  have hRe : Tendsto (fun x => Real.exp (-(C 0 + C x))) (𝓝 h)
      (𝓝 (Real.exp (-(C 0 + C h)))) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hLim
  have hLog := (Real.continuousAt_log (Real.exp_pos (-(C 0 + C h))).ne').tendsto.comp hRe
  simp only [Function.comp_def, Real.log_exp] at hLog
  have hFinal := hLog.neg.sub_const (C 0)
  simp only [neg_neg, add_sub_cancel_left] at hFinal
  exact hFinal

/-- **Kubo's Gaussian dephasing formula without a continuity hypothesis on `C`.** For a
centered Gaussian frequency process with continuous paths and stationary covariance `C`,
`E[exp(i∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)`. -/
theorem kubo_gaussian_increment_dephasing_of_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (C : ℝ → ℝ)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P) =
      (Real.exp (-kuboGaussianPhaseExponent C (t - s)) : ℂ) :=
  kubo_gaussian_increment_dephasing P X hX hCont C
    (gaussian_stationary_covariance_continuous P X hX hCont C hCenter hCov) hCenter hCov hst

/-- Two-time correlation of the phase-modulated dipole, without a continuity hypothesis
on `C`: the general Kubo kernel at the lag `t - s`. -/
theorem kubo_gaussian_phase_dipole_correlation_of_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ : ℝ) (C : ℝ → ℝ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      kuboGaussianCovarianceKernel ω₀ C (t - s) :=
  kubo_gaussian_phase_dipole_correlation P X ω₀ C
    (gaussian_stationary_covariance_continuous P X hX hCont C hCenter hCov)
    hX hCont hCenter hCov t s

/-- Kubo line shape for general Gaussian modulation without a continuity hypothesis on
`C`: the periodogram limit is the Fourier transform of the general Kubo kernel, which is
real and nonnegative. -/
theorem kubo_gaussian_line_shape_and_spectrum_of_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℝ)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν)) ∧
      (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν).re :=
  kubo_gaussian_line_shape_and_spectrum P X ω₀ ν C
    (gaussian_stationary_covariance_continuous P X hX hCont C hCenter hCov)
    hγ hGrowth hX hCont hMeasX hCenter hCov

end Coelestis.Spectroscopy
