import Coelestis.Spectroscopy.KuboContinuousPathLineShape
import BrownianMotion.Gaussian.BrownianMotion

/-!
# SP-13 · Kubo line shape for the stationary Ornstein–Uhlenbeck frequency process

**Theory.** Kubo's stochastic line shape: a transition frequency `ω₀ + X(t)` modulated
by a stationary centered Gaussian–Markov process with covariance `Δ² exp(-|t - s|/τ)`
gives the dipole correlation `exp(iω₀ t) exp(-Δ²τ²(e^{-|t|/τ} + |t|/τ - 1))`, and the
absorption line shape is its Fourier transform (Wiener–Khinchin). The continuous-path
module `KuboContinuousPathLineShape` proves this for every centered Gaussian process
with this covariance, continuous sample paths and measurable time slices. This module
removes the remaining existence gap: such a process exists, so those theorems are not
vacuous for `Δ ≠ 0`.

**Setting.** The probability space is the vendored Brownian-motion space
(`gaussianLimit` on `ℝ≥0 → ℝ`, with the Kolmogorov–Chentsov modification `brownian`,
whose paths are continuous for every sample). The frequency process is the time-changed
Brownian motion
`kuboOUProcess Δ τ ω u = Δ e^{-u/τ} B(e^{2u/τ})`,
a stationary Ornstein–Uhlenbeck process on the whole real line. Assumptions: `τ > 0`;
`Δ ≠ 0` only for the integrable line-shape kernel (for `Δ = 0` the line is a delta).

**Proof sketch.** The process is a deterministic time change and deterministic scaling
of a Gaussian process, hence Gaussian (`comp_right`, `smul`). Its paths are continuous
because Brownian paths and the time change are. Each time slice is a constant multiple
of a measurable Brownian slice. Its mean is zero, and
`E[X(u) X(v)] = Δ² e^{-(u+v)/τ} min(e^{2u/τ}, e^{2v/τ}) = Δ² e^{-|v-u|/τ}`
from the Brownian covariance `min s t`. The continuous-path theorems then apply with no
further hypothesis.

**Not covered.** The weak-drive theorem keeps SP-20's first-order rotating-wave
amplitude equation with zero initial amplitude as its model. Quantum detailed balance,
a model-free Wiener–Khinchin theorem for general stationary processes, and the
Hamiltonian derivation of the amplitude equation are outside this version.

Catalogue: SP-13 (parent), building on SP-13.1–SP-13.4 (`KuboContinuousPathLineShape`).
Uses the vendored `BrownianMotion` library (RemyDegenne/brownian-motion, Apache-2.0).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform NNReal

namespace Coelestis.Spectroscopy

/-- Stationary Ornstein–Uhlenbeck frequency process on the Brownian-motion probability
space, by the time change `X(u) = Δ e^{-u/τ} B(e^{2u/τ})` of Brownian motion `B`. -/
noncomputable def kuboOUProcess (Δ τ : ℝ) (ω : ℝ≥0 → ℝ) (u : ℝ) : ℝ :=
  Δ * Real.exp (-u / τ) * brownian (Real.toNNReal (Real.exp (2 * u / τ))) ω

/-- The time-changed Brownian motion is a Gaussian process. -/
private lemma kuboOU_isGaussianProcess (Δ τ : ℝ) :
    IsGaussianProcess (fun u ω => kuboOUProcess Δ τ ω u) gaussianLimit := by
  have h := (isGaussianProcess_brownian.comp_right
    (fun u : ℝ => Real.toNNReal (Real.exp (2 * u / τ)))).smul
    (fun u : ℝ => Δ * Real.exp (-u / τ))
  simpa only [smul_eq_mul, Function.comp_apply, kuboOUProcess] using h

/-- Every sample path of the time-changed Brownian motion is continuous. -/
private lemma kuboOU_continuous (Δ τ : ℝ) (ω : ℝ≥0 → ℝ) :
    Continuous (kuboOUProcess Δ τ ω) := by
  have hB : Continuous (fun t : ℝ≥0 => brownian t ω) := continuous_brownian ω
  have hT : Continuous (fun u : ℝ => Real.toNNReal (Real.exp (2 * u / τ))) :=
    continuous_real_toNNReal.comp (by fun_prop)
  exact (by fun_prop : Continuous fun u : ℝ => Δ * Real.exp (-u / τ)).mul (hB.comp hT)

/-- Each time slice is measurable. -/
private lemma kuboOU_measurable (Δ τ u : ℝ) :
    Measurable fun ω => kuboOUProcess Δ τ ω u :=
  (measurable_brownian _).const_mul (Δ * Real.exp (-u / τ))

/-- The process is centered. -/
private lemma kuboOU_integral (Δ τ u : ℝ) :
    (∫ ω, kuboOUProcess Δ τ ω u ∂gaussianLimit) = 0 := by
  simp only [kuboOUProcess]
  rw [integral_const_mul, isBrownianReal_brownian.toIsPreBrownianReal.integral_eval, mul_zero]

/-- Second moment of Brownian motion: `E[B(a) B(b)] = min a b`. -/
private lemma brownian_integral_mul (a b : ℝ≥0) :
    (∫ ω, brownian a ω * brownian b ω ∂gaussianLimit) = min (a : ℝ) b := by
  have hB := isBrownianReal_brownian.toIsPreBrownianReal
  have hc := covariance_eq_sub (μ := gaussianLimit)
    ((isGaussianProcess_brownian.hasGaussianLaw_eval a).memLp_two)
    ((isGaussianProcess_brownian.hasGaussianLaw_eval b).memLp_two)
  rw [hB.covariance_eval, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero] at hc
  simpa only [Pi.mul_apply, NNReal.coe_min] using hc.symm

/-- The time-changed Brownian motion has the stationary exponential covariance. -/
private lemma kuboOU_cov (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) (u v : ℝ) :
    (∫ ω, kuboOUProcess Δ τ ω u * kuboOUProcess Δ τ ω v ∂gaussianLimit) =
      Δ ^ 2 * Real.exp (-|v - u| / τ) := by
  have hEq : (fun ω => kuboOUProcess Δ τ ω u * kuboOUProcess Δ τ ω v) = fun ω =>
      (Δ ^ 2 * (Real.exp (-u / τ) * Real.exp (-v / τ))) *
        (brownian (Real.toNNReal (Real.exp (2 * u / τ))) ω *
          brownian (Real.toNNReal (Real.exp (2 * v / τ))) ω) := by
    funext ω
    simp only [kuboOUProcess]
    ring
  rw [hEq, integral_const_mul, brownian_integral_mul,
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc]
  congr 1
  rcases le_total u v with huv | hvu
  · have hle : Real.exp (2 * u / τ) ≤ Real.exp (2 * v / τ) :=
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr (by linarith))
    rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr huv), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · have hle : Real.exp (2 * v / τ) ≤ Real.exp (2 * u / τ) :=
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr (by linarith))
    rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hvu), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- The stationary Ornstein–Uhlenbeck process built from Brownian motion satisfies every
hypothesis of the continuous-path Kubo theorems: it is a Gaussian process with continuous
sample paths, measurable time slices, zero mean and covariance `Δ² e^{-|v-u|/τ}`. -/
theorem kubo_ou_process_hypotheses (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsGaussianProcess (fun u ω => kuboOUProcess Δ τ ω u) gaussianLimit ∧
      (∀ ω, Continuous (kuboOUProcess Δ τ ω)) ∧
      (∀ u, Measurable fun ω => kuboOUProcess Δ τ ω u) ∧
      (∀ u, (∫ ω, kuboOUProcess Δ τ ω u ∂gaussianLimit) = 0) ∧
      (∀ u v, (∫ ω, kuboOUProcess Δ τ ω u * kuboOUProcess Δ τ ω v ∂gaussianLimit) =
        Δ ^ 2 * Real.exp (-|v - u| / τ)) :=
  ⟨kuboOU_isGaussianProcess Δ τ, kuboOU_continuous Δ τ, kuboOU_measurable Δ τ,
    kuboOU_integral Δ τ, kuboOU_cov Δ hτ⟩

/-- Two-time correlation of the dipole phase-modulated by the Ornstein–Uhlenbeck process:
the stationary Kubo covariance kernel at the lag `t - s`. -/
theorem kubo_ou_dipole_correlation (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) (t s : ℝ) :
    (∫ ω, kuboPhaseDipole (kuboOUProcess Δ τ) ω₀ ω t *
        conj (kuboPhaseDipole (kuboOUProcess Δ τ) ω₀ ω s) ∂gaussianLimit) =
      kuboCovarianceKernel ω₀ Δ τ (t - s) :=
  kubo_phase_dipole_correlation_of_continuous gaussianLimit (kuboOUProcess Δ τ) ω₀ Δ hτ
    (kuboOU_isGaussianProcess Δ τ) (kuboOU_continuous Δ τ) (kuboOU_integral Δ τ)
    (kuboOU_cov Δ hτ) t s

/-- Kubo line shape for the Ornstein–Uhlenbeck frequency process, with no analytic
hypothesis: the normalized expected periodogram of the phase-modulated dipole converges
to the Fourier transform of the Kubo covariance kernel, which is real and nonnegative. -/
theorem kubo_ou_line_shape_and_spectrum (ω₀ ν Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole (kuboOUProcess Δ τ) ω₀) ν ω t‖ ^ 2) : ℂ)
          ∂gaussianLimit))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) ∧
      (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).re :=
  kubo_line_shape_and_spectrum_of_continuous_paths gaussianLimit (kuboOUProcess Δ τ)
    ω₀ ν Δ τ hΔ hτ (kuboOU_isGaussianProcess Δ τ) (kuboOU_continuous Δ τ)
    (kuboOU_measurable Δ τ) (kuboOU_integral Δ τ) (kuboOU_cov Δ hτ)

/-- Weak-drive absorption rate for the Ornstein–Uhlenbeck-modulated dipole: for the
first-order rotating-wave amplitude equation with zero initial amplitude, the mean
transition probability per unit time converges to the squared coupling times the Kubo
line shape. -/
theorem kubo_ou_weak_drive_absorption (ω₀ ν Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (a : (ℝ≥0 → ℝ) → ℝ → ℂ) (g : ℂ) (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω)
      (g * demodulatedDipole (kuboPhaseDipole (kuboOUProcess Δ τ) ω₀) ν ω t) t) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂gaussianLimit))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) :=
  kubo_weak_drive_absorption_of_continuous_paths gaussianLimit (kuboOUProcess Δ τ)
    ω₀ ν Δ τ hΔ hτ (kuboOU_isGaussianProcess Δ τ) (kuboOU_continuous Δ τ)
    (kuboOU_measurable Δ τ) (kuboOU_integral Δ τ) (kuboOU_cov Δ hτ) a g hInitial hDrive

end Coelestis.Spectroscopy
